/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands
import Strata.DirectVerifier
import Lean

namespace StrataTest.DirectVerifierBodies

def bodyExecutionProgram := #strata
program Core;
procedure helper(x : int, out result : int)
opaque { result := x; };
procedure wrapper(x : int, out result : int)
opaque { call helper(x, out result); };
procedure property__identity(x : int)
{
  var result : int;
  call wrapper(x, out result);
  assert [identity]: result == x;
};
#end

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

example : Strata.DirectVerifier.Correct bodyExecutionProgram
    { procedure := "property__identity", obligation := "identity",
      bodyProcedures := ["wrapper"] } := by
  gen_direct_vcs
  run_tac
    Lean.Elab.Tactic.liftMetaTactic1 fun goal => do
      let original := ShareCommon.shareCommon' (← goal.getType)
      let target ← Lean.Meta.withTransparency .default <|
        Lean.Meta.reduce original (explicitOnly := false) (skipTypes := false)
      let target := ShareCommon.shareCommon' target
      let next ← Lean.Meta.mkFreshExprMVar target
      let some proof ← Strata.Meta.denotationOfGoal 0 false original target next
        | throwError "Normalized target differs from the generated VC"
      goal.assign proof
      return next.mvarId!
  repeat' constructor
  all_goals intros
  all_goals simp_all

#guard (Strata.DirectVerifier.genVCs bodyExecutionProgram
  { procedure := "property__identity", obligation := "identity",
    bodyProcedures := ["missing"] }).isNone


def recursiveExecutionProgram := #strata
program Core;
procedure recursive(x : int, out result : int)
opaque { call recursive(x, out result); };
procedure property__recursive(x : int)
{
  var result : int;
  call recursive(x, out result);
  assert [recursive_result]: result == x;
};
#end

#guard (Strata.DirectVerifier.genVCs recursiveExecutionProgram
  { procedure := "property__recursive", obligation := "recursive_result",
    bodyProcedures := ["recursive"] }).isNone

end StrataTest.DirectVerifierBodies
