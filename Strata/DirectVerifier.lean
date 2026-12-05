/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.MetaVerifier
public import Strata.Languages.Core.DDMTransform.Translate
import Strata.Languages.Core.Verifier
import Strata.Transform.IrrelevantAxioms
public meta import Lean.Meta.Tactic.Util
public meta import Lean.Meta.Tactic.Unfold
public meta import Lean.Meta.Tactic.Rewrite
public meta import Lean.Meta.Tactic.Replace
public meta import Lean.Meta.Eval
import Lean.Meta.Tactic.Util -- shake: keep
import Lean.Meta.Tactic.Unfold -- shake: keep
import Lean.Meta.Tactic.Rewrite -- shake: keep
import Lean.Meta.Tactic.Replace -- shake: keep
import Lean.Meta.Eval -- shake: keep

public section

open Lean Meta Elab Tactic

namespace Strata.DirectVerifier
open Strata.SMT

deriving instance DecidableEq for SMTConstructor
deriving instance ToExpr for SMTConstructor

structure Options where
  procedure : String
  obligation : String
  useArrayTheory : Bool := true
  vcgen : Core.VCGenMode := .wp
  /-- Execute these procedures and the available bodies they reach, retaining abstract contracts. -/
  bodyProcedures : List String := []
  deriving Repr, Inhabited, DecidableEq

structure VC where
  label : String
  ctx : SanitizedContext
  datatypes : DT.Decls
  assumptions : List SMT.Term
  goal : SMT.Term
  deriving Repr, Inhabited, DecidableEq

deriving instance ToExpr for VC

private def prunePreludeAxioms (program : Core.Program)
    (ob : Imperative.ProofObligation Core.Expression) :
    Imperative.ProofObligation Core.Expression := Id.run do
  -- Dropping assumptions strengthens assert obligations. Covers must retain them.
  if ob.property == .cover then return ob
  let ob := Core.pruneUnusedDefinitions ob
  let axiomNames := program.decls.filterMap fun decl =>
    match decl with | .ax a _ => some a.name | _ => none
  let seeds := (ob.obligation.getOps.flatMap Core.seedNames) ++
    (Core.seedExprs ob.assumptions (Std.HashSet.ofList axiomNames)).toList.flatMap
      (fun e => e.getOps.flatMap Core.seedNames)
  let cache := Core.IrrelevantAxioms.Cache.build program
  let labels := Core.IrrelevantAxioms.getIrrelevantAxioms program cache seeds
  return { ob with assumptions := Core.removeLabeled ob.assumptions labels }

def encodeVC (E : Core.Env) (ob : Imperative.ProofObligation Core.Expression)
    (options : Options) : Option VC := do
  let smtCtx := { Core.SMT.Context.default with
    datatypes := .ofFactory E.datatypes, useArrayTheory := options.useArrayTheory }
  let encState : Core.SMTEncodeState := .init { ctx := smtCtx }
  let (encoded, _) ← (Core.encodeObligationToSMT E.factory encState ob).toOption
  let dts ← encoded.ctx.denotedDatatypes
  -- A true assertion needs neither assumptions nor their function context.
  if ob.property != .cover && encoded.goal == .prim (.bool true) then
    return ⟨ob.label, {}, [], [], encoded.goal⟩
  let defs := encoded.varDefs.map fun d =>
    Strata.SMT.Factory.eq (.app (.uf ⟨d.name, [], d.ty⟩) [] d.ty) d.body
  return ⟨ob.label, SanitizedContext.ofEncoded encoded, dts, defs ++ encoded.assumptions, encoded.goal⟩

def genVCs (program : StrataDDM.Program) (options : Options) : Option (List VC) := do
  -- The passive VC modes do not yet have soundness proofs.
  if options.vcgen == .uwp || options.vcgen == .usp then none
  let (coreProgram, errors) := Strata.TransM.run default (Strata.translateProgram program)
  if !errors.isEmpty || (coreProgram.findProcByString? options.procedure).isNone then none
  if options.bodyProcedures.any (fun name => (coreProgram.findProcByString? name).isNone) then none
  let exposed := Std.HashSet.ofList
    (options.bodyProcedures ++ coreProgram.toProcedureCG.getAllCalleesClosure options.bodyProcedures)
  let coreProgram := { coreProgram with decls := coreProgram.decls.map fun decl =>
    match decl with
    | .proc p md =>
      if exposed.contains (Core.CoreIdent.toPretty p.header.name) then
        match p.body with
        | .structured ss _ => .proc { p with body := .structured ss false } md
        | .cfg g _ => .proc { p with body := .cfg g false } md
        | .abstract => decl
      else decl
    | _ => decl }
  let verifyOptions := { Core.VerifyOptions.default with
    verbose := .quiet
    useArrayTheory := options.useArrayTheory
    vcgen := options.vcgen
    proceduresToVerify := some [options.procedure] }
  let core ← (Core.genVCsWithError coreProgram verifyOptions).toOption
  if !core.any (fun (_, ob) => ob.label == options.obligation) then none
  core.mapM fun (E, ob) => encodeVC E (prunePreludeAxioms coreProgram ob) options

noncomputable def denoteVCs : List VC → Option Prop
  | [] => some True
  | vc :: rest => do
    let p ← denoteQuery vc.ctx.toCore vc.assumptions vc.goal (some vc.datatypes)
    let q ← denoteVCs rest
    return p ∧ q

noncomputable def Correct (program : StrataDDM.Program) (options : Options) : Prop :=
  ((genVCs program options).bind denoteVCs).getD False

private unsafe def generatedVCs (program options : Expr) : MetaM (List VC × Expr × Expr) := do
  let expression := mkApp2 (.const ``genVCs []) program options
  let vcsType := mkApp (.const ``Option [0]) (mkApp (.const ``List [0]) (.const ``VC []))
  let some vcs ← Meta.evalExpr (Option (List VC)) vcsType expression |
    throwError "Failed to generate verification conditions"
  let equality := mkApp3 (.const ``Eq [1]) vcsType expression (toExpr (some vcs))
  let proof ← Strata.Meta.nativeDecide equality
  return (vcs, toExpr vcs, proof)

private unsafe def genDirectVCsUnsafe (goal : MVarId) : MetaM MVarId := do
  let ty ← goal.getType
  let some (program, options) := ty.app2? ``Correct | throwError "Expected DirectVerifier.Correct"
  let goal ← Meta.unfoldTarget goal ``Correct
  let (vcs, _, proof) ← generatedVCs program options
  let rewritten ← goal.rewrite (← goal.getType) proof
  let goal ← goal.replaceTargetEq rewritten.eNew rewritten.eqProof
  logInfo m!"Generated {vcs.length} verification conditions: {repr (vcs.map VC.label)}"
  return goal

@[implemented_by genDirectVCsUnsafe]
meta opaque genDirectVCs (goal : MVarId) : MetaM MVarId

elab "gen_direct_vcs" : tactic => do
  replaceMainGoal [← genDirectVCs (← getMainGoal)]
end Strata.DirectVerifier
