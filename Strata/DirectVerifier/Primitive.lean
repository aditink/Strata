/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.DirectVerifier
import all Strata.MetaVerifier
import all Strata.DirectVerifier
import all Strata.DL.SMT.Denote
public import Lean
public meta import Lean

public section

open Lean Meta Elab Tactic
open Strata.SMT
namespace Strata.DirectVerifier.Primitive

theorem denoteVCs_nil : Strata.DirectVerifier.denoteVCs [] = some True := by
  rfl

theorem cons (vc : Strata.DirectVerifier.VC) (rest : List Strata.DirectVerifier.VC)
    (p q : Prop)
    (hq : denoteQuery vc.ctx.toCore vc.assumptions vc.goal (some vc.datatypes) = some p)
    (hr : Strata.DirectVerifier.denoteVCs rest = some q) :
    Strata.DirectVerifier.denoteVCs (vc :: rest) = some (p ∧ q) := by
  simp only [Strata.DirectVerifier.denoteVCs, hq, hr, bind, Option.bind, pure, Pure.pure]

theorem correct (program : StrataDDM.Program) (options : Strata.DirectVerifier.Options)
    (vcs : List Strata.DirectVerifier.VC) (p : Prop)
    (hg : Strata.DirectVerifier.genVCs program options = some vcs)
    (hd : Strata.DirectVerifier.denoteVCs vcs = some p) (hp : p) :
    Strata.DirectVerifier.Correct program options := by
  simpa only [Strata.DirectVerifier.Correct, hg, bind, Option.bind, hd,
    Option.getD_some] using hp

private unsafe def generate (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let some (program, options) := (← goal.getType).app2? ``Strata.DirectVerifier.Correct
    | throwError "Expected DirectVerifier.Correct"
  let vcType := toTypeExpr Strata.DirectVerifier.VC
  let (vcs, vcsE, hg) ← Strata.DirectVerifier.generatedVCs program options
  let mut restE := toExpr ([] : List Strata.DirectVerifier.VC)
  let mut pE := mkConst ``True
  let mut hp := mkConst ``True.intro
  let mut hd := mkConst ``denoteVCs_nil
  let mut goals := []
  for vc in vcs.reverse do
    let vcE := toExpr vc
    let scE := toExpr vc.ctx
    let tsE := toExpr vc.assumptions
    let tE := toExpr vc.goal
    let dtsE := toExpr vc.datatypes
    let den ← Strata.SMT.ProofGen.proveQueryDatatypes
      vc.ctx scE vc.assumptions tsE vc.goal tE vc.datatypes dtsE
    let obligation ← Meta.mkFreshExprMVar den.rhs
    let mv := obligation.mvarId!
    let hd' ← mkAppM ``cons #[vcE, restE, den.rhs, pE, den.proof, hd]
    let hp' ← mkAppM ``And.intro #[obligation, hp]
    pE := mkAnd den.rhs pE
    hd := hd'
    hp := hp'
    restE := mkApp3 (.const ``List.cons [0]) vcType vcE restE
    goals := mv :: goals
  goal.assign (← mkAppM ``correct #[program, options, vcsE, pE, hg, hd, hp])
  return goals

@[implemented_by generate]
private meta opaque generateSafe (goal : MVarId) : MetaM (List MVarId)

elab "gen_primitive_direct_vcs" : tactic => do
  replaceMainGoal (← generateSafe (← getMainGoal))
end Strata.DirectVerifier.Primitive
