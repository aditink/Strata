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
