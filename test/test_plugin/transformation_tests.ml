open Ditto
open Fleche
open Ditto_test_support.Test_support
open Test_case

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
  test_proof_transformation mock_test_add_time_take doc ()

let test_add_time_taken_multi_nodes_line (doc : Doc.t) () : unit =
  let mock_test_add_time_take =
    Transformations.fold_add_time_taken_with_clock ~now:fake_clock
  in
  test_proof_transformation mock_test_add_time_take doc ()

let test_tree_transformation
    (tree_transformation :
      Rocq_document.t ->
      Syntax_node.t Nary_tree.t ->
      (Transforming_step.t list, Error.t) result) (doc : Doc.t) () : unit =
  let uri_str = Lang.LUri.File.to_string_uri doc.uri in
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let parsed_target = get_target uri_str in

  let new_doc =
    Transformations.apply_proof_tree_transformation tree_transformation doc
  in

  let new_doc_res = Result.map document_to_range_representation_pairs new_doc in
  Alcotest.(check (result (list (pair string range_testable)) error_testable))
    "The two list should be the same " (Ok parsed_target) new_doc_res

let tests =
  [
    test "ex_add_proof_node_simple.v"
      "test adding a Proof node to a simple proof"
      (test_proof_transformation Transformations.add_proof_node_if_missing);
    test "ex_add_proof_node_comment_before_existing.v"
      "test preserving a Proof node after a comment"
      (test_proof_transformation Transformations.add_proof_node_if_missing);
    test "ex_add_proof_node_comment_before_tac.v"
      "test adding a Proof node before a comment and tactic"
      (test_proof_transformation Transformations.add_proof_node_if_missing);
    test "ex_add_proof_node_empty.v" "test preserving an empty proof body"
      test_add_proof_node_empty_proof;
    test "ex_add_proof_node_comment_empty.v"
      "test preserving a comment-only proof body"
      test_add_proof_node_empty_proof;
    test "ex_admit_transform_simple.v" "test admitting a simple proof"
      (test_proof_transformation Transformations.admit_proof);
    test "ex_admit_transform_no_op.v" "test admitting an already admitted proof"
      (test_proof_transformation Transformations.admit_proof);
    test "ex_admit_transform_aborted_proof.v" "test admitting an aborted proof"
      (test_proof_transformation Transformations.admit_proof);
    test "ex_admit_and_comment_simple.v"
      "test admitting and commenting a simple proof"
      (test_proof_transformation Transformations.admit_and_comment_proof_steps);
    test "ex_auto1.v" "test replacing simple auto with all the taken steps"
      (test_proof_transformation Transformations.replace_auto_with_steps);
    test "ex_auto2.v" "test replacing branching auto with all the taken steps"
      (test_proof_transformation Transformations.replace_auto_with_steps);
    test "ex_command_oneliner.v"
      "test turning into a oneliner a proof with commands "
      (test_tree_transformation Transformations.turn_into_oneliner);
    test "ex_curly_braces_oneliner.v"
      "test turning into a oneliner a proof with curly braces"
      (test_tree_transformation Transformations.turn_into_oneliner);
    test "ex_admit_oneliner.v"
      "test turning into a oneliner an admitted proof (should do nothing)"
      (test_tree_transformation Transformations.turn_into_oneliner);
    (* TODO: Fix *)
    (* test "ex_proof_with.v" "test turning into a oneliner a proof using Proof with" (test_tree_transformation Transformations.turn_into_oneliner); *)
    (* TODO: Fix *)
    (* test "ex_goal_select_oneliner.v" "test turning into a oneliner a proof with a goal selector" (test_tree_transformation Transformations.turn_into_oneliner); *)
    (* test "ex_match_oneliner.v" "test turning into a oneliner a proof with a match ltac" (test_tree_transformation Transformations.turn_into_oneliner); *)
    test "ex_explicit_intros.v"
      "test making explicit the fresh variables of a simple intros"
      (test_proof_transformation Transformations.explicit_fresh_variables);
    test "ex_explicit_assert.v"
      "test making explicit the fresh variables of a simple assert"
      (test_proof_transformation Transformations.explicit_fresh_variables);
    test "ex_explicit_induction.v"
      "test making explicit the fresh variables of a simple induction"
      (test_proof_transformation Transformations.explicit_fresh_variables);
    test "ex_explicit_induction_list.v"
      "test making explicit the fresh variables of a list induction"
      (test_proof_transformation Transformations.explicit_fresh_variables);
    test "ex_explicit_induction_long_inductive.v"
      "test making explicit the fresh variables of an induction with two \
       induction hypotheses"
      (test_proof_transformation Transformations.explicit_fresh_variables);
    test "ex_explicit_apply.v" "test making apply arguments explicit"
      (test_proof_transformation Transformations.explicit_apply);
    test "ex_explicit_apply_already_explicit.v"
      "test explicit apply leaves explicit args unchanged"
      (test_proof_transformation Transformations.explicit_apply);
    test "ex_explicit_apply_in_then.v" "test explicit apply inside a TacThen"
      (test_proof_transformation Transformations.explicit_apply);
    test "ex_explicit_apply_nothing_deducible.v"
      "text explicit apply nothing deducible"
      (test_proof_transformation Transformations.explicit_apply);
    test "ex_explicit_apply_in_assert.v"
      "test explicit apply inside an assert by"
      (test_proof_transformation Transformations.explicit_apply);
    test "ex_explicit_apply_with_simple.v" "test explicit simple apply with"
      (test_proof_transformation Transformations.explicit_apply);
    test "ex_explicit_apply_partial.v" "test explicit apply with partial args"
      (test_proof_transformation Transformations.explicit_apply);
    test "ex_explicit_apply_comma1.v"
      "test explicit apply with multiple lemmas supplied"
      (test_proof_transformation Transformations.explicit_apply);
    test "ex_explicit_apply_identic_tactics.v"
      "test explicit apply with two identical tactics"
      (test_proof_transformation Transformations.explicit_apply);
    test "ex_explicit_apply_different_diags.v"
      "test explicit apply with two different diagnostics"
      (test_proof_transformation Transformations.explicit_apply);
    test "ex_explicit_apply_equivalent_diags.v"
      "make apply explicit when both goals infer the same arguments"
      (test_proof_transformation Transformations.explicit_apply);
    test "ex_eliminate_apply_with_simple.v"
      "test eliminating apply with in a simple case"
      (test_proof_transformation Transformations.eliminate_apply_with);
    test "ex_eliminate_apply_with_two_with.v"
      "test eliminating apply with with two parameters"
      (test_proof_transformation Transformations.eliminate_apply_with);
    test "ex_eliminate_apply_with_partial.v"
      "test eliminating apply with and keeping partial arguments"
      (test_proof_transformation Transformations.eliminate_apply_with);
    test "ex_eliminate_apply_with_term.v"
      "test eliminating apply with supplying terms"
      (test_proof_transformation Transformations.eliminate_apply_with);
    test "ex_eliminate_apply_with_named.v" "test eliminating a named apply with"
      (test_proof_transformation Transformations.eliminate_apply_with);
    test "ex_eliminate_apply_with_assert_prefix.v"
      "test eliminating an apply with inside an assert"
      (test_proof_transformation Transformations.eliminate_apply_with);
    test "ex_apply_failed_prefix.v"
      "skip failed prefixes and rewrite a later solve alternative"
      (test_proof_transformation Transformations.eliminate_apply_with);
    test "ex_eliminate_apply_with_second_branch.v"
      "test eliminating apply in the second branch of a tactic"
      (test_proof_transformation Transformations.eliminate_apply_with);
    test "ex_eliminate_apply_with_agreeing_diags.v"
      "test eliminating apply with two agreeing diags after split"
      (test_proof_transformation Transformations.eliminate_apply_with);
    test "ex_eliminate_apply_with_goal_select.v"
      "test eliminating apply with inside a goal selector"
      (test_proof_transformation Transformations.eliminate_apply_with);
    test "ex_intro_failed_prefix.v"
      "skip failed replays before and including intro"
      (test_proof_transformation Transformations.name_identifier_in_intro);
    test "ex_induction_to_destruct_simple.v"
      "test a simple replacement of induction by destruct"
      (test_proof_transformation
         Transformations.replace_induction_by_destruct_when_possible);
    test "ex_induction_to_destruct_tacthen.v"
      "test replacing induction by destruct under TacThen"
      (test_proof_transformation
         Transformations.replace_induction_by_destruct_when_possible);
    test "ex_induction_to_destruct_tacthens.v"
      "test replacing induction by destruct under TacThens"
      (test_proof_transformation
         Transformations.replace_induction_by_destruct_when_possible);
    test "ex_induction_to_destruct_prev_ih.v"
      "test replacing induction by destruct with previous IH present"
      (test_proof_transformation
         Transformations.replace_induction_by_destruct_when_possible);
    test "ex_induction_to_destruct_no_op.v"
      "test replacing induction by destruct keeping induction"
      (test_proof_transformation
         Transformations.replace_induction_by_destruct_when_possible);
    (* test "ex_induction_to_destruct_subject_named_ih.v" "test replacing induction by destruct with IHx present" (test_proof_transformation Transformations.replace_induction_by_destruct_when_possible); *)

    (* test "ex_induction_to_destruct_induction_principle_provided.v" "test replacing induction by destruct when an explicit induction \
         principe is provided" (test_proof_transformation Transformations.replace_induction_by_destruct_when_possible); *)
    test "ex_proof_with_remove.v"
      "test removing \"Proof with\" from a simple proof"
      (test_proof_transformation Transformations.remove_proof_with);
    test "ex_proof_with_remove_multiple.v"
      "test removing \"Proof with\" with multiple elipsises"
      (test_proof_transformation Transformations.remove_proof_with);
    test "ex_add_time_taken_simple.v" "test adding time taken on a simple proof"
      test_add_time_taken_simple;
    test "ex_add_time_taken_multi_nodes_line.v"
      "test adding time taken with multiple node in a line"
      test_add_time_taken_multi_nodes_line;
    test "ex_remove_lemma_simple.v"
      "test removing a single named lemma in a simple context"
      (test_doc_transformation (Transformations.remove_proofs_named [ "foo" ]));
    test "ex_remove_lemma_hint_db.v"
      "test removing a single named lemma and hints mentionning it"
      (test_doc_transformation (Transformations.remove_proofs_named [ "foo" ]));
    test "ex_goal_select_flattening_single.v"
      "test flattening a single goal selector"
      (test_proof_transformation Transformations.flatten_goal_selectors);
    (* test "ex_goal_select_flattening_all.v" "test flattening an 'all' goal selector by duplication" (test_proof_transformation Transformations.flatten_goal_selectors); *)
    test "ex_auto3.v" "test replacing auto with zarith"
      (test_proof_transformation Transformations.replace_auto_with_steps);
    (* test "ex_auto4.v" "test replacing auto with backtracking by steps" test_replace_auto_with_backtracking; *)
  ]
