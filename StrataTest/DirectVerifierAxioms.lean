/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands
import Strata.DirectVerifier

namespace StrataTest.DirectVerifierAxioms

def program := #strata
program Core;
datatype Unused { UnusedBox(value : int) };
function unused_function(value : Unused) : Unused;
axiom [unused_axiom]: forall value : Unused :: unused_function(value) == value;
function needed() : int;
axiom [needed_positive]: int.gt(needed(), 0);
procedure property__positive()
{
  assert [positive]: int.ge(needed(), 0);
};
#end

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

#guard match Strata.DirectVerifier.genVCs program
    {procedure := "property__positive", obligation := "positive"} with
  | none => false
  | some vcs => !vcs.isEmpty && vcs.all (fun vc =>
      vc.datatypes.isEmpty &&
      !(vc.ctx.ufs.any (fun f => f.id == "unused_function")) &&
      vc.ctx.ufs.any (fun f => f.id == "needed"))

#guard match Strata.DirectVerifier.genVCs program
    {procedure := "property__positive", obligation := "positive", vcgen := .symexec .never} with
  | none => false
  | some vcs => !vcs.isEmpty && vcs.all (fun vc =>
      vc.datatypes.isEmpty &&
      !(vc.ctx.ufs.any (fun f => f.id == "unused_function")) &&
      vc.ctx.ufs.any (fun f => f.id == "needed"))

def wrongBody := #strata
program Core;
procedure offset(x : int, out result : int)
opaque { result := int.add(x, 1); };
procedure property__offset(x : int)
{
  var result : int;
  call offset(x, out result);
  assert [identity]: result == x;
};
#end

#guard match Strata.DirectVerifier.genVCs wrongBody
    {procedure := "property__offset", obligation := "identity",
     bodyProcedures := ["offset"], vcgen := .symexec .never} with
  | none => false
  | some vcs => vcs.any (fun vc => vc.label == "identity" &&
      vc.goal != .prim (.bool true) && !vc.ctx.ufs.isEmpty)

def coverProgram := #strata
program Core;
procedure property__cover(x : int)
{
  assume [positive]: int.gt(x, 0);
  cover [reachable]: true;
  assert [anchor]: true;
};
#end

#guard match Strata.DirectVerifier.genVCs coverProgram
    {procedure := "property__cover", obligation := "anchor", vcgen := .symexec .never} with
  | none => false
  | some vcs => vcs.any (fun vc => vc.label == "reachable" && !vc.ctx.ufs.isEmpty)

#guard ([Core.VCGenMode.uwp, .usp]).all fun mode =>
  (Strata.DirectVerifier.genVCs program
    {procedure := "property__positive", obligation := "positive", vcgen := mode}).isNone

end StrataTest.DirectVerifierAxioms
