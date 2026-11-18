/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.MetaVerifier
public import Strata.Languages.Core.DDMTransform.Translate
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
  deriving Repr, Inhabited, DecidableEq

structure VC where
  label : String
  ctx : SanitizedContext
  datatypes : DT.Decls
  assumptions : List SMT.Term
  goal : SMT.Term
  deriving Repr, Inhabited, DecidableEq

deriving instance ToExpr for VC

def encodeVC (E : Core.Env) (ob : Imperative.ProofObligation Core.Expression)
    (options : Options) : Option VC := do
  let smtCtx := { Core.SMT.Context.default with
    datatypes := .ofFactory E.datatypes, useArrayTheory := options.useArrayTheory }
  let encState : Core.SMTEncodeState := .init { ctx := smtCtx }
  let (encoded, _) ← (Core.encodeObligationToSMT E.factory encState ob).toOption
  let dts ← encoded.ctx.denotedDatatypes
  let defs := encoded.varDefs.map fun d =>
    Strata.SMT.Factory.eq (.app (.uf ⟨d.name, [], d.ty⟩) [] d.ty) d.body
  return ⟨ob.label, SanitizedContext.ofCore encoded.ctx, dts, defs ++ encoded.assumptions, encoded.goal⟩

def genVCs (program : StrataDDM.Program) (options : Options) : Option (List VC) := do
  let (coreProgram, errors) := Strata.TransM.run default (Strata.translateProgram program)
  if !errors.isEmpty || (coreProgram.findProcByString? options.procedure).isNone then none
  let verifyOptions := { Core.VerifyOptions.default with
    verbose := .quiet
    useArrayTheory := options.useArrayTheory
    proceduresToVerify := some [options.procedure] }
  let core ← (Core.genVCsWithError coreProgram verifyOptions).toOption
  if !core.any (fun (_, ob) => ob.label == options.obligation) then none
  core.mapM fun (E, ob) => encodeVC E ob options

noncomputable def denoteVCs : List VC → Option Prop
  | [] => some True
  | vc :: rest => do
    let p ← denoteQuery vc.ctx.toCore vc.assumptions vc.goal (some vc.datatypes)
    let q ← denoteVCs rest
    return p ∧ q

noncomputable def Correct (program : StrataDDM.Program) (options : Options) : Prop :=
  ((genVCs program options).bind denoteVCs).getD False

private unsafe def genDirectVCsUnsafe (goal : MVarId) : MetaM MVarId := do
  let ty ← goal.getType
  let some (program, options) := ty.app2? ``Correct | throwError "Expected DirectVerifier.Correct"
  let goal ← Meta.unfoldTarget goal ``Correct
  let expression := mkApp2 (.const ``genVCs []) program options
  let vcsType := mkApp (.const ``Option [0]) (mkApp (.const ``List [0]) (.const ``VC []))
  let some vcs ← Meta.evalExpr (Option (List VC)) vcsType expression |
    throwError "Failed to generate verification conditions"
  let equality := mkApp3 (.const ``Eq [1]) vcsType expression (toExpr (some vcs))
  let proof ← Strata.Meta.nativeDecide equality
  let rewritten ← goal.rewrite (← goal.getType) proof
  let goal ← goal.replaceTargetEq rewritten.eNew rewritten.eqProof
  logInfo m!"Generated {vcs.length} verification conditions: {repr (vcs.map VC.label)}"
  return goal

@[implemented_by genDirectVCsUnsafe]
meta opaque genDirectVCs (goal : MVarId) : MetaM MVarId

elab "gen_direct_vcs" : tactic => do
  replaceMainGoal [← genDirectVCs (← getMainGoal)]
end Strata.DirectVerifier
