open Ditto
open Fleche
open Ditto_test_support.Test_support
open Test_case

let check_rename (doc : Doc.t) () =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation Transformations.rename_definition doc ()

let tests =
  [
    test "ex_rename_definition_in_proof_steps.v"
      "test renaming definition Foo to Bar in proof steps" check_rename;
    test "ex_rename_definition_fold_unfold.v"
      "test renaming Foo to Bar in fold and unfold" check_rename;
    test "ex_rename_definition_variable.v"
      "test renaming a Variable from Foo to Bar" check_rename;
    test "ex_rename_definition_cbv.v"
      "test renaming in cbv delta from Foo to Bar" check_rename;
    test "ex_rename_definition_cbn.v"
      "test renaming in cbn delta from Foo to Bar" check_rename;
    test "ex_rename_definition_lazy.v"
      "test renaming in lazy delta from Foo to Bar" check_rename;
    test "ex_rename_definition_exists_tac.v"
      "test renaming in exists tactic from Foo to Bar" check_rename;
    test "ex_rename_definition_pattern_match_ltac.v"
      "test renaming in pattern match from Foo to Bar" check_rename;
    test "ex_rename_definition_class.v" "test renaming in class from Foo to Bar"
      check_rename;
    test "ex_rename_definition_field_class.v"
      "test renaming in class field from Foo to Bar" check_rename;
    test "ex_rename_definition_class_field_noop.v"
      "test no-op rename in class field definitions" check_rename;
    test "ex_rename_definition_patch_pp_class_bug.v"
      "test renaming in class field from Foo to Bar patch pp class bug"
      check_rename;
    test "ex_rename_definition_assert_by.v"
      "test renaming in assert by X from Foo to Bar" check_rename;
    test "ex_rename_definition_notation_state.v"
      "test renaming a definition inside a local definition state from Foo to \
       Bar"
      check_rename;
    test "ex_rename_definition_notation_state_assert.v"
      "test renaming an assert inside a local notation state" check_rename;
    test "ex_rename_definition_notation_state_definition_body.v"
      "test renaming a definition body inside a local notation state"
      check_rename;
    test "ex_rename_definition_notation_state_definition_name.v"
      "test renaming a definition name inside a local notation state"
      check_rename;
    test "ex_rename_definition_notation_state_definition_type.v"
      "test renaming a definition type inside a local notation state"
      check_rename;
    test "ex_rename_definition_user_ltac.v"
      "test renaming in user ltac call parameters from Foo to Bar" check_rename;
    (* test "ex_rename_definition_ltac_notation.v" "test renaming in Ltac notation parameters from Foo to Bar" check_rename; *)
  ]
