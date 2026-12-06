/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DirectVerifier.Primitive
public meta import Strata.DirectVerifier.Primitive

public section

open Lean (addDecl mkApp mkApp2 mkApp3 mkApp4 toExpr)
open Lean.Meta
open Strata.SMT

run_meta do
  let datatypes : DT.Decls :=
    [("Box", [{ name := "MkBox", args := [("value", .prim .int)] }])]
  let box : UF := { id := "b", args := [], out := .constr "Box" [] }
  let readBox : IF :=
    { id := "read", args := [{ id := "x", ty := .constr "Box" [] }], out := .prim .int,
      body := .app (.datatype_op .selector "value")
        [.var { id := "x", ty := .constr "Box" [] }] (.prim .int) }
  let context : SanitizedContext := { ufs := #[box], ifs := #[readBox] }
  let b : Strata.SMT.Term := .app (.uf box) [] (.constr "Box" [])
  let assumptions : List Strata.SMT.Term :=
    [.app .eq [b, .app (.datatype_op .constructor "MkBox") [.prim (.int 7)] (.constr "Box" [])]
      (.prim .bool)]
  let goal : Strata.SMT.Term :=
    .app .and [.app (.datatype_op .tester "MkBox") [b] (.prim .bool),
      .app .eq [.app (.uf readBox.toUF) [b] (.prim .int), .prim (.int 7)] (.prim .bool)]
      (.prim .bool)
  let den ← ProofGen.proveQueryDatatypes context (toExpr context)
    assumptions (toExpr assumptions) goal (toExpr goal) datatypes (toExpr datatypes)
  Lean.withExporting (Lean.Meta.check den.proof) true
  let ty := mkApp3 (.const ``Eq [1]) (mkApp (.const ``Option [0]) (.sort 0))
    (mkApp4 (.const ``denoteQuery [])
      (mkApp (.const ``SanitizedContext.toCore []) (toExpr context))
      (toExpr assumptions) (toExpr goal) (toExpr (some datatypes)))
    (mkApp2 (.const ``Option.some [0]) (.sort 0) den.rhs)
  addDecl (.thmDecl {
    name := `Strata.DatatypeProofConsumer.query_denotation
    levelParams := []
    type := ty
    value := den.proof })
