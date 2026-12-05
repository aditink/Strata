/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata
import Strata.DirectVerifier

def directCallProgram := #strata
program Core;
procedure get(out r : int) { r := 0; };
procedure property__value() {
  var result : int;
  call get(out result);
  assert [value]: result == 0;
};
#end

example : Strata.DirectVerifier.Correct directCallProgram
    { procedure := "property__value", obligation := "value" } := by
  gen_direct_vcs
  repeat' constructor
  all_goals intros <;> simp_all [denoteBoolTermFromContext.closeTermEnv]

example : (Strata.DirectVerifier.genVCs directCallProgram
    { procedure := "property__value", obligation := "missing" }).isNone = true := by
  native_decide

def directRecursiveProgram := #strata
program Core;
procedure recur(out r : int) { call recur(out r); };
procedure property__recursive() {
  var result : int;
  call recur(out result);
  assert [recursive]: result == 0;
};
#end

example : (Strata.DirectVerifier.genVCs directRecursiveProgram
    { procedure := "property__recursive", obligation := "recursive" }).isNone = true := by
  native_decide

def directBranchProgram := #strata
program Core;
procedure choose(x : int, out r : int) {
  if (int.gt(x, 0)) { r := 1; } else { r := 0; }
};
procedure property__branch(x : int) {
  var result : int;
  call choose(x, out result);
  assert [branch]: int.le(0, result);
};
#end

example : (Strata.DirectVerifier.genVCs directBranchProgram
    { procedure := "property__branch", obligation := "branch" }).isSome = true := by
  native_decide

def directIdentityProgram := #strata
program Core;
procedure identity(x : int, out r : int) { r := x; };
procedure property__identity(x : int) {
  var result : int;
  call identity(x, out result);
  assert [identity]: result == x;
};
#end

example : Strata.DirectVerifier.Correct directIdentityProgram
    { procedure := "property__identity", obligation := "identity" } := by
  gen_direct_vcs
  run_tac
    Lean.Elab.Tactic.liftMetaTactic1 fun goal => do
      let target ← Lean.Meta.withTransparency .all <|
        Lean.Meta.reduce (← goal.getType) (skipTypes := false)
      goal.change target
  repeat' constructor
  all_goals intros <;> simp_all
