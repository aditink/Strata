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

private theorem query_empty (sc : SanitizedContext) (ts : List Strata.SMT.Term) (t : Strata.SMT.Term) :
    denoteQuery sc.toCore ts t (some []) = denoteQuery sc.toCore ts t := by
  simp [denoteQuery, SanitizedContext.toCore]

private theorem cons (vc : Strata.DirectVerifier.VC) (rest : List Strata.DirectVerifier.VC)
    (p q : Prop)
    (hq : denoteQuery vc.ctx.toCore vc.assumptions vc.goal (some vc.datatypes) = some p)
    (hr : Strata.DirectVerifier.denoteVCs rest = some q) :
    Strata.DirectVerifier.denoteVCs (vc :: rest) = some (p ∧ q) := by
  simp only [Strata.DirectVerifier.denoteVCs, hq, hr, bind, Option.bind, pure, Pure.pure]

private theorem correct (program : StrataDDM.Program) (options : Strata.DirectVerifier.Options)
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
  let mut hd ← mkEqRefl (mkApp2 (.const ``Option.some [0]) (.sort 0) pE)
  let mut goals := []
  for vc in vcs.reverse do
    unless vc.datatypes.isEmpty do throwError "Datatype VC needs existing datatype path: {vc.label}"
    let vcE := toExpr vc
    let scE := mkApp (.const ``Strata.DirectVerifier.VC.ctx []) vcE
    let tsE := mkApp (.const ``Strata.DirectVerifier.VC.assumptions []) vcE
    let tE := mkApp (.const ``Strata.DirectVerifier.VC.goal []) vcE
    let mv ← Strata.SMT.createGoal (vc.label, vc.ctx, vc.assumptions, vc.goal)
    let P ← mv.getType
    let (den, hquery, hP) ← Strata.Meta.denoteQueryProof vc.label vc.ctx scE vc.assumptions tsE vc.goal tE P (.mvar mv)
    let he := mkApp3 (mkConst ``query_empty) scE tsE tE
    let hquery ← mkAppM ``Eq.trans #[he, hquery]
    let hd' ← mkAppM ``cons #[vcE, restE, den, pE, hquery, hd]
    let hp' ← mkAppM ``And.intro #[hP, hp]
    pE := mkAnd den pE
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
