open Ditto
open Fleche
open Ditto_test_support.Test_support
open Test_case

let test_renaming_def_in_proof_steps (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_renaming_def_fold_unfold_in_proof_steps (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_renaming_def_in_variable (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_renaming_def_in_cbv (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_renaming_def_in_cbn (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_renaming_def_in_lazy (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_rename_in_exists_tac (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_rename_in_assert_by_tac (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_rename_in_pattern_match_ltac (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_rename_in_class (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_rename_in_class_field (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_rename_in_class_field_noop (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_rename_patch_pp_class_bug (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_rename_in_notation_state (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_rename_in_user_ltac (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let test_rename_in_ltac_notation (doc : Doc.t) () : unit =
  Unix.putenv "DITTO_ARG0"
    "./test/fixtures/unit_test_fixtures/specs_rename_test.json";
  test_doc_transformation doc Transformations.rename_definition ()

let tests =
  [
    test "ex_rename_definition_in_proof_steps.v"
      "test renaming definition Foo to Bar in proof steps"
      test_renaming_def_in_proof_steps;
    test "ex_rename_definition_fold_unfold.v"
      "test renaming Foo to Bar in fold and unfold"
      test_renaming_def_fold_unfold_in_proof_steps;
    test "ex_rename_definition_variable.v"
      "test renaming a Variable from Foo to Bar" test_renaming_def_in_variable;
    test "ex_rename_definition_cbv.v"
      "test renaming in cbv delta from Foo to Bar" test_renaming_def_in_cbv;
    test "ex_rename_definition_cbn.v"
      "test renaming in cbn delta from Foo to Bar" test_renaming_def_in_cbn;
    test "ex_rename_definition_lazy.v"
      "test renaming in lazy delta from Foo to Bar" test_renaming_def_in_lazy;
    test "ex_rename_definition_exists_tac.v"
      "test renaming in exists tactic from Foo to Bar" test_rename_in_exists_tac;
    test "ex_rename_definition_pattern_match_ltac.v"
      "test renaming in pattern match from Foo to Bar"
      test_rename_in_pattern_match_ltac;
    test "ex_rename_definition_class.v" "test renaming in class from Foo to Bar"
      test_rename_in_class;
    test "ex_rename_definition_field_class.v"
      "test renaming in class field from Foo to Bar" test_rename_in_class_field;
    test "ex_rename_definition_class_field_noop.v"
      "test no-op rename in class field definitions"
      test_rename_in_class_field_noop;
    test "ex_rename_definition_patch_pp_class_bug.v"
      "test renaming in class field from Foo to Bar patch pp class bug"
      test_rename_patch_pp_class_bug;
    test "ex_rename_definition_assert_by.v"
      "test renaming in assert by X from Foo to Bar"
      test_rename_in_assert_by_tac;
    test "ex_rename_definition_notation_state.v"
      "test renaming a definition inside a local definition state from Foo to \
       Bar"
      test_rename_in_notation_state;
    test "ex_rename_definition_notation_state_assert.v"
      "test renaming an assert inside a local notation state"
      test_rename_in_notation_state;
    test "ex_rename_definition_notation_state_definition_body.v"
      "test renaming a definition body inside a local notation state"
      test_rename_in_notation_state;
    test "ex_rename_definition_notation_state_definition_name.v"
      "test renaming a definition name inside a local notation state"
      test_rename_in_notation_state;
    test "ex_rename_definition_notation_state_definition_type.v"
      "test renaming a definition type inside a local notation state"
      test_rename_in_notation_state;
    test "ex_rename_definition_user_ltac.v"
      "test renaming in user ltac call parameters from Foo to Bar"
      test_rename_in_user_ltac;
    (* test "ex_rename_definition_ltac_notation.v" "test renaming in Ltac notation parameters from Foo to Bar" test_rename_in_user_ltac; *)
  ]
