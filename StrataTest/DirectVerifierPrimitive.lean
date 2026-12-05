/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands
import Strata.DirectVerifier.Primitive

namespace StrataTest.DirectVerifierPrimitive

def scalarProgram := #strata
program Core;
procedure identity(x : int, out result : int)
opaque { result := x; };
procedure property__nonnegative(x : int)
{
  assume [positive]: int.gt(x, 0);
  var result : int;
  call identity(x, out result);
  assert [nonnegative]: int.ge(result, 0);
};
#end

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

example : Strata.DirectVerifier.Correct scalarProgram
    {procedure := "property__nonnegative", obligation := "nonnegative",
     bodyProcedures := ["identity"], vcgen := .symexec .never} := by
  gen_primitive_direct_vcs
  all_goals intros
  all_goals simp_all
  all_goals omega

example : True := by
  fail_if_success
    have : Strata.DirectVerifier.Correct scalarProgram
        {procedure := "property__nonnegative", obligation := "nonnegative",
         vcgen := .symexec .never} := by
      gen_primitive_direct_vcs
      all_goals intros
      all_goals simp_all
      all_goals omega
  trivial

def datatypeProgram := #strata
program Core;
datatype Box { MkBox(value : int) };
procedure property__fixed(x : Box)
{
  assert [fixed]: x == MkBox(0);
};
#end

/-- error: Datatype VC needs existing datatype path: fixed -/
#guard_msgs in
example : Strata.DirectVerifier.Correct datatypeProgram
    {procedure := "property__fixed", obligation := "fixed", vcgen := .symexec .never} := by
  gen_primitive_direct_vcs

end StrataTest.DirectVerifierPrimitive
