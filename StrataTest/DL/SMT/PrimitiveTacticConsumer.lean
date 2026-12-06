/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DirectVerifier.Primitive
public meta import Strata.DirectVerifier.Primitive
public import StrataDDM.SourcedProgram
public import StrataDDM.AST
public import Strata.Languages.Core.DDMTransform.Grammar
meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

public section

namespace Strata.PrimitiveTacticConsumer

def program := #strata
program Core;
procedure check() {
  assert [ok]: true;
};
#end

theorem primitive_tactic_consumer :
    Strata.DirectVerifier.Correct program { procedure := "check", obligation := "ok" } := by
  gen_primitive_direct_vcs
  all_goals
    change ∀ (_ _ : Int → Int), True
    intro _ _
    trivial

end Strata.PrimitiveTacticConsumer
