open Ditto
open Fleche
open Ditto_test_support.Test_support
open Test_case

let test_add_proof_node_simple_proof (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.add_proof_node_if_missing ()

let test_add_proof_node_empty_proof (doc : Doc.t) () : unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let new_doc =
    Transformations.apply_proof_transformation
      Transformations.add_proof_node_if_missing doc
  in
  Alcotest.(check (result (list (pair string range_testable)) error_testable))
    "An empty or comment-only proof body should remain unchanged"
    (Ok (document_to_range_representation_pairs doc))
    (Result.map document_to_range_representation_pairs new_doc)

let test_admit_simple_proof (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.admit_proof ()

let test_admit_admitted_proof (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.admit_proof ()

let test_admit_aborted_proof (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.admit_proof ()

let test_admit_and_comment_simple (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.admit_and_comment_proof_steps ()

let test_replacing_simple_auto_by_steps (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.replace_auto_with_steps ()

let test_replace_multiple_branch_auto_by_steps (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.replace_auto_with_steps ()

let test_replace_auto_using_zarith_by_steps (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.replace_auto_with_steps ()

let explicit_fresh_variables_simple_intros (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_fresh_variables ()

let explicit_fresh_variables_simple_assert (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_fresh_variables ()

let explicit_fresh_variables_simple_induction (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_fresh_variables ()

let explicit_fresh_variables_list_induction (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_fresh_variables ()

let explicit_fresh_variables_two_induction_hypotheses (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_fresh_variables ()

let explicit_apply_simple (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_apply ()

let explicit_apply_already_explicit (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_apply ()

let explicit_apply_in_tac_then (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_apply ()

let explicit_apply_nothing_deducible (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_apply ()

let explicit_apply_in_assert (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_apply ()

let explicit_apply_with_simple (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_apply ()

let explicit_apply_partial_args (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_apply ()

let explicit_apply_with_comma_simple (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.explicit_apply ()

let test_remove_proof_with_simple (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.remove_proof_with ()

let test_remove_proof_with_multiple (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.remove_proof_with ()

let test_flattening_goal_select_simple (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.flatten_goal_selectors ()

let test_flattening_goal_select_all (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.flatten_goal_selectors ()

let test_flattening_goal_select_range (doc : Doc.t) () : unit =
  test_proof_transformation doc Transformations.flatten_goal_selectors ()

let test_replacing_induction_by_destruct_simple (doc : Doc.t) () : unit =
  test_proof_transformation doc
    Transformations.replace_induction_by_destruct_when_possible ()

let test_replacing_induction_by_destruct_no_op (doc : Doc.t) () : unit =
  test_proof_transformation doc
    Transformations.replace_induction_by_destruct_when_possible ()

let test_replacing_induction_by_destruct_existing_ih (doc : Doc.t) () : unit =
  test_proof_transformation doc
    Transformations.replace_induction_by_destruct_when_possible ()

let test_replacing_induction_by_destruct_provided_induction_principle
    (doc : Doc.t) () : unit =
  test_proof_transformation doc
    Transformations.replace_induction_by_destruct_when_possible ()

let test_replace_induction_by_destruct_intro_pattern (doc : Doc.t) () : unit =
  test_proof_transformation doc
    Transformations.replace_induction_by_destruct_when_possible ()

let fake_clock =
  let time = ref 0.0 in
  fun () ->
    let current = !time in
    time := current +. 0.25;
    current

let test_add_time_taken_simple (doc : Doc.t) () : unit =
  let mock_test_add_time_take =
    Transformations.fold_add_time_taken_with_clock ~now:fake_clock
  in
  test_proof_transformation doc mock_test_add_time_take ()

let test_add_time_taken_multi_nodes_line (doc : Doc.t) () : unit =
  let mock_test_add_time_take =
    Transformations.fold_add_time_taken_with_clock ~now:fake_clock
  in
  test_proof_transformation doc mock_test_add_time_take ()

let test_remove_named_proofs_simple (doc : Doc.t) () : unit =
  let transformation = Transformations.remove_proofs_named [ "foo" ] in
  test_doc_transformation doc transformation ()

let test_remove_named_and_mentioning_hints (doc : Doc.t) () : unit =
  let transformation = Transformations.remove_proofs_named [ "foo" ] in
  test_doc_transformation doc transformation ()

let test_tree_transformation (doc : Doc.t)
    (tree_transformation :
      Rocq_document.t ->
      Syntax_node.t Nary_tree.t ->
      (Transforming_step.t list, Error.t) result) () : unit =
  let uri_str = Lang.LUri.File.to_string_uri doc.uri in
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let parsed_target = get_target uri_str in

  let new_doc =
    Transformations.apply_proof_tree_transformation tree_transformation doc
  in

  let new_doc_res = Result.map document_to_range_representation_pairs new_doc in
  Alcotest.(check (result (list (pair string range_testable)) error_testable))
    "The two list should be the same " (Ok parsed_target) new_doc_res

let test_turn_into_oneliner_with_commands (doc : Doc.t) () : unit =
  test_tree_transformation doc Transformations.turn_into_oneliner ()

let test_turn_into_onliner_with_curly_braces (doc : Doc.t) () : unit =
  test_tree_transformation doc Transformations.turn_into_oneliner ()

let test_turn_into_oneliner_admitted (doc : Doc.t) () : unit =
  test_tree_transformation doc Transformations.turn_into_oneliner ()

let test_turn_into_oneliner_proof_with (doc : Doc.t) () : unit =
  test_tree_transformation doc Transformations.turn_into_oneliner ()

let test_turn_into_onliner_goal_select (doc : Doc.t) () : unit =
  test_tree_transformation doc Transformations.turn_into_oneliner ()

let test_turn_into_onliner_match (doc : Doc.t) () : unit =
  test_tree_transformation doc Transformations.turn_into_oneliner ()

let tests =
  [
    test "ex_add_proof_node_simple.v"
      "test adding a Proof node to a simple proof"
      test_add_proof_node_simple_proof;
    test "ex_add_proof_node_comment_before_existing.v"
      "test preserving a Proof node after a comment"
      test_add_proof_node_simple_proof;
    test "ex_add_proof_node_comment_before_tac.v"
      "test adding a Proof node before a comment and tactic"
      test_add_proof_node_simple_proof;
    test "ex_add_proof_node_empty.v" "test preserving an empty proof body"
      test_add_proof_node_empty_proof;
    test "ex_add_proof_node_comment_empty.v"
      "test preserving a comment-only proof body"
      test_add_proof_node_empty_proof;
    test "ex_admit_transform_simple.v" "test admitting a simple proof"
      test_admit_simple_proof;
    test "ex_admit_transform_no_op.v" "test admitting an already admitted proof"
      test_admit_admitted_proof;
    test "ex_admit_transform_aborted_proof.v" "test admitting an aborted proof"
      test_admit_aborted_proof;
    test "ex_admit_and_comment_simple.v"
      "test admitting and commenting a simple proof"
      test_admit_and_comment_simple;
    test "ex_auto1.v" "test replacing simple auto with all the taken steps"
      test_replacing_simple_auto_by_steps;
    test "ex_auto2.v" "test replacing branching auto with all the taken steps"
      test_replace_multiple_branch_auto_by_steps;
    test "ex_command_oneliner.v"
      "test turning into a oneliner a proof with commands "
      test_turn_into_oneliner_with_commands;
    test "ex_curly_braces_oneliner.v"
      "test turning into a oneliner a proof with curly braces"
      test_turn_into_onliner_with_curly_braces;
    test "ex_admit_oneliner.v"
      "test turning into a oneliner an admitted proof (should do nothing)"
      test_turn_into_oneliner_admitted;
    (* TODO: Fix *)
    (* test "ex_proof_with.v" "test turning into a oneliner a proof using Proof with" test_turn_into_oneliner_proof_with; *)
    (* TODO: Fix *)
    (* test "ex_goal_select_oneliner.v" "test turning into a oneliner a proof with a goal selector" test_turn_into_onliner_goal_select; *)
    (* test "ex_match_oneliner.v" "test turning into a oneliner a proof with a match ltac" test_turn_into_onliner_match; *)
    test "ex_explicit_intros.v"
      "test making explicit the fresh variables of a simple intros"
      explicit_fresh_variables_simple_intros;
    test "ex_explicit_assert.v"
      "test making explicit the fresh variables of a simple assert"
      explicit_fresh_variables_simple_assert;
    test "ex_explicit_induction.v"
      "test making explicit the fresh variables of a simple induction"
      explicit_fresh_variables_simple_induction;
    test "ex_explicit_induction_list.v"
      "test making explicit the fresh variables of a list induction"
      explicit_fresh_variables_list_induction;
    test "ex_explicit_induction_long_inductive.v"
      "test making explicit the fresh variables of an induction with two \
       induction hypotheses"
      explicit_fresh_variables_two_induction_hypotheses;
    test "ex_explicit_apply.v" "test making apply arguments explicit"
      explicit_apply_simple;
    test "ex_explicit_apply_already_explicit.v"
      "test explicit apply leaves explicit args unchanged"
      explicit_apply_already_explicit;
    test "ex_explicit_apply_in_then.v" "test explicit apply inside a TacThen"
      explicit_apply_in_tac_then;
    test "ex_explicit_apply_nothing_deducible.v"
      "text explicit apply nothing deducible" explicit_apply_nothing_deducible;
    test "ex_explicit_apply_in_assert.v"
      "test explicit apply inside an assert by" explicit_apply_in_assert;
    test "ex_explicit_apply_with_simple.v" "test explicit simple apply with "
      explicit_apply_with_simple;
    test "ex_explicit_apply_partial.v" "test explicit apply with partial args"
      explicit_apply_partial_args;
    test "ex_explicit_apply_comma1.v"
      "test explicit apply with multiple lemmas supplied"
      explicit_apply_with_comma_simple;
    test "ex_induction_to_destruct_simple.v"
      "test a simple replacement of induction by destruct"
      test_replacing_induction_by_destruct_simple;
    test "ex_induction_to_destruct_tacthen.v"
      "test replacing induction by destruct under TacThen"
      test_replacing_induction_by_destruct_simple;
    test "ex_induction_to_destruct_tacthens.v"
      "test replacing induction by destruct under TacThens"
      test_replacing_induction_by_destruct_simple;
    test "ex_induction_to_destruct_prev_ih.v"
      "test replacing induction by destruct with previous IH present"
      test_replacing_induction_by_destruct_simple;
    test "ex_induction_to_destruct_no_op.v"
      "test replacing induction by destruct keeping induction"
      test_replacing_induction_by_destruct_no_op;
    (* test "ex_induction_to_destruct_subject_named_ih.v" "test replacing induction by destruct with IHx present" test_replacing_induction_by_destruct_existing_ih; *)

    (* test "ex_induction_to_destruct_induction_principle_provided.v" "test replacing induction by destruct when an explicit induction \
         principe is provided" test_replacing_induction_by_destruct_provided_induction_principle; *)
    test "ex_proof_with_remove.v"
      "test removing \"Proof with\" from a simple proof"
      test_remove_proof_with_simple;
    test "ex_proof_with_remove_multiple.v"
      "test removing \"Proof with\" with multiple elipsises"
      test_remove_proof_with_multiple;
    test "ex_add_time_taken_simple.v" "test adding time taken on a simple proof"
      test_add_time_taken_simple;
    test "ex_add_time_taken_multi_nodes_line.v"
      "test adding time taken with multiple node in a line"
      test_add_time_taken_multi_nodes_line;
    test "ex_remove_lemma_simple.v"
      "test removing a single named lemma in a simple context"
      test_remove_named_proofs_simple;
    test "ex_remove_lemma_hint_db.v"
      "test removing a single named lemma and hints mentionning it"
      test_remove_named_and_mentioning_hints;
    test "ex_goal_select_flattening_single.v"
      "test flattening a single goal selector"
      test_flattening_goal_select_simple;
    (* test "ex_goal_select_flattening_all.v" "test flattening an 'all' goal selector by duplication" test_flattening_goal_select_all; *)
    test "ex_auto3.v" "test replacing auto with zarith"
      test_replace_auto_using_zarith_by_steps;
    (* test "ex_auto4.v" "test replacing auto with backtracking by steps" test_replace_auto_with_backtracking; *)
  ]
