open Ditto
open Fleche
open Ditto_test_support.Test_support
open Test_case

let test_creating_valid_syntax_node_from_string (_ : Doc.t) () : unit =
  let node =
    Syntax_node.syntax_node_of_string "Compute 1 + 1." Code_point.origin
  in
  let node_repr = Result.map Syntax_node.repr node in

  Alcotest.(
    check
      (result string error_testable)
      "The node should be created without error" (Ok "Compute 1 + 1.") node_repr)

let test_creating_invalid_syntax_node_from_string (_ : Doc.t) () : unit =
  let node =
    Syntax_node.syntax_node_of_string "Compute Illegal grammar"
      Code_point.origin
  in
  let node_repr = Result.map Syntax_node.repr node in

  Alcotest.(
    check
      (result string error_testable)
      "The node creation should return an error"
      (Error
         (Error.of_string "'.' expected after [lconstr] (in [query_command])"))
      node_repr)

let test_creating_invalid_proof_not_enough_nodes_zero (_ : Doc.t) () : unit =
  let proof = Proof.of_nodes [] in
  let proof_status = Result.map Proof.status proof in

  Alcotest.(
    check
      (result proof_status_testable error_testable)
      "Creating a proof with no nodes should not succeed"
      (Error.string_to_or_error
         "Not enough elements to create a proof from the nodes.\nnodes: []")
      proof_status)

let test_creating_invalid_proof_not_enough_nodes_one (_ : Doc.t) () : unit =
  let valid_start = node "Theorem th : forall n : nat, n = n." in

  let proof = Proof.of_nodes [ valid_start ] in
  let proof_status = Result.map Proof.status proof in

  Alcotest.(
    check
      (result proof_status_testable error_testable)
      "Creating a proof with an invalid starting node should not succeed"
      (Error.format_to_or_error
         "Not enough elements to create a proof from the nodes.\nnodes: [%s]"
         (Syntax_node.repr valid_start))
      proof_status)

let test_creating_a_proof_invalid_starting_node (_ : Doc.t) () : unit =
  let invalid_start = node "Compute 1 + 1." in
  let valid_end = node "Qed." in

  let proof = Proof.of_nodes [ invalid_start; valid_end ] in

  let proof_status = Result.map Proof.status proof in

  Alcotest.(
    check
      (result proof_status_testable error_testable)
      "Creating a proof with an invalid starting node should not succeed"
      (Error.format_to_or_error
         "The provided first node (%s) can't open a proof"
         (Syntax_node.repr invalid_start))
      proof_status)

let test_creating_a_proof_invalid_closing_node (_ : Doc.t) () : unit =
  let valid_start = node "Theorem th : forall n : nat, n = n." in
  let valid_proof_step = node "easy." in
  let invalid_end = node "Compute 1 + 1." in

  let proof = Proof.of_nodes [ valid_start; valid_proof_step; invalid_end ] in

  let proof_status = Result.map Proof.status proof in

  Alcotest.(
    check
      (result proof_status_testable error_testable)
      "Creating a proof with an invalid closing node should not succeed"
      (Error.format_to_or_error "(%s) is not a valid closing node"
         (Syntax_node.repr invalid_end))
      proof_status)

let test_is_auto_simple_auto (_ : Doc.t) () : unit =
  Alcotest.(check bool)
    "auto. should be detected by is_auto" true
    (Syntax_node.is_auto (node "auto."))

let test_is_auto_auto_three (_ : Doc.t) () : unit =
  Alcotest.(check bool)
    "auto 3. should be detected by is_auto" true
    (Syntax_node.is_auto (node "auto 3."))

let test_not_is_auto_eauto (_ : Doc.t) () : unit =
  Alcotest.(check bool)
    "eauto should not be detected by is_auto" false
    (Syntax_node.is_auto (node "eauto."))

let test_not_is_auto_trivial (_ : Doc.t) () : unit =
  Alcotest.(check bool)
    "trivial should not be detected by is_auto" false
    (Syntax_node.is_auto (node "trivial."))

let test_not_is_auto_composed (_ : Doc.t) () : unit =
  Alcotest.(check bool)
    "auto composed with other nodes should not be detected by is_auto" false
    (Syntax_node.is_auto (node "auto; easy."))

let test_is_exists_simple (_ : Doc.t) () : unit =
  Alcotest.(check bool)
    "exists X. should be detected by is_exists" true
    (Syntax_node.is_exists (node "exists X."))

let test_not_is_exists_eexists (_ : Doc.t) () : unit =
  Alcotest.(check bool)
    "eexists X. should not be detected by is_exists" false
    (Syntax_node.is_exists (node "eexists X."))

let test_is_intros_simple (_ : Doc.t) () : unit =
  Alcotest.(check bool)
    "intros. should be detected by is_intros" true
    (Syntax_node.is_intros (node "intros."))

let test_is_intros_with_params (_ : Doc.t) () : unit =
  Alcotest.(check bool)
    "intros A B C. should be detected by is_intros" true
    (Syntax_node.is_intros (node "intros A B C."))

let test_is_intros_with_intro_pattern (_ : Doc.t) () : unit =
  Alcotest.(check bool)
    "intros [A | B]. should be detected by is_intros" true
    (Syntax_node.is_intros (node "intros [ A | B]."))

let test_is_intros_with_nested_intro_pattern (_ : Doc.t) () : unit =
  Alcotest.(check bool)
    "intros A B C [D | E ]. should be detected by is_intros" true
    (Syntax_node.is_intros (node "intros A B C [D | E]."))

let test_reformat_keep_id (_ : Doc.t) () : unit =
  let content_node = node "Compute 1 + 1." in

  let reformatted_node = Syntax_node.reformat content_node in
  let reformat_id =
    Result.map (fun (x : Syntax_node.t) -> x.id) reformatted_node
  in

  Alcotest.(check (result uuidm_testable error_testable))
    "Should return the same id" (Ok content_node.id) reformat_id

let test_creating_simple_a_then_b (_ : Doc.t) () : unit =
  let code_point_b = point ~line:1 ~char:0 in
  let a = node ~start:Code_point.origin "idtac." in
  let b = node ~start:code_point_b "idtac." in
  let a_then_b = Syntax_node.apply_tac_then a b () in
  let a_then_b_repr = Result.map Syntax_node.repr a_then_b in

  Alcotest.(
    check
      (result string error_testable)
      "a then b should be constructed correctly" (Ok "idtac; idtac.")
      a_then_b_repr)

let test_creating_a_then_b_assert_by (_ : Doc.t) () : unit =
  let code_point_b = point ~line:1 ~char:0 in
  let a =
    node ~start:Code_point.origin
      "assert (forall A : Prop, (A -> A) /\\ (A -> A)) by (split;auto)."
  in
  let b = node ~start:code_point_b "reflexivity." in

  let a_then_b = Syntax_node.apply_tac_then a b () in
  let a_then_b_repr = Result.map Syntax_node.repr a_then_b in

  Alcotest.(
    check
      (result string error_testable)
      "a then b should be constructed correctly"
      (Ok
         "assert (forall A : Prop, (A -> A) /\\ (A -> A)) by (split; auto); \
          reflexivity.")
      a_then_b_repr)

let test_creating_simple_a_thens_b (_ : Doc.t) () : unit =
  let code_point_b = point ~line:1 ~char:0 in
  let a = node ~start:Code_point.origin "reflexivity." in
  let b = node ~start:code_point_b "reflexivity." in
  let a_thens_b = Syntax_node.apply_tac_thens a [ b ] () in
  let a_thens_b_repr = Result.map Syntax_node.repr a_thens_b in

  Alcotest.(
    check
      (result string error_testable)
      "a then b should be constructed correctly"
      (Ok "reflexivity; [ reflexivity ].") a_thens_b_repr)

let test_creating_a_thens_nothing (_ : Doc.t) () : unit =
  let a = node ~start:Code_point.origin "reflexivity." in
  let a_thens_nothing = Syntax_node.apply_tac_thens a [] () in
  let a_thens_nothing_repr = Result.map Syntax_node.repr a_thens_nothing in
  Alcotest.(
    check
      (result string error_testable)
      "a thens nothing should be constructed correctly"
      (Ok "reflexivity; [  ].") a_thens_nothing_repr)

let test_get_goal_select_all (_ : Doc.t) () : unit =
  let node = node "all:simpl." in

  let goal_selector = Syntax_node.get_goal_selector_opt node in

  let expected : Goal_select_view.t option = Some Goal_select_view.SelectAll in

  Alcotest.(check (option goal_select_view_testable))
    "The correct goal selector should be retrieved (SelectAll)" expected
    goal_selector

let test_goal_select_nth_selector (_ : Doc.t) () : unit =
  let node = node "1:simpl." in

  let goal_selector = Syntax_node.get_goal_selector_opt node in

  let expected : Goal_select_view.t option =
    Some (Goal_select_view.SelectList [ Goal_select_view.NthSelector 1 ])
  in

  Alcotest.(check (option goal_select_view_testable))
    "The correct goal selector should be retrieved SelectList (SelectNth 1)"
    expected goal_selector

let test_goal_select_single_range (_ : Doc.t) () : unit =
  let node = node "1-2:simpl." in

  let goal_selector = Syntax_node.get_goal_selector_opt node in

  let expected : Goal_select_view.t option =
    Some (Goal_select_view.SelectList [ Goal_select_view.RangeSelector (1, 2) ])
  in

  Alcotest.(check (option goal_select_view_testable))
    "The correct goal selector should be retrieved SelectList (RangeSelector \
     (1,2))"
    expected goal_selector

let test_goal_select_multiple_selector (_ : Doc.t) () : unit =
  let node = node "1-2,3-4:simpl." in

  let goal_selector = Syntax_node.get_goal_selector_opt node in

  let expected : Goal_select_view.t option =
    Some
      (Goal_select_view.SelectList
         [
           Goal_select_view.RangeSelector (1, 2);
           Goal_select_view.RangeSelector (3, 4);
         ])
  in

  Alcotest.(check (option goal_select_view_testable))
    "The correct goal selector should be retrieved SelectList (RangeSelector \
     (1,2); (RangeSelector (3,4)))"
    expected goal_selector

let test_drop_goal_selector_nth (_ : Doc.t) () : unit =
  let node = node "1:simpl." in
  let node_without_selector = Syntax_node.drop_goal_selector node in

  let has_goal_selector =
    Syntax_node.get_goal_selector_opt node_without_selector |> Option.is_empty
  in

  Alcotest.(
    check bool "The node selector should be None" true has_goal_selector)

let test_creating_select_already_focused (_ : Doc.t) () : unit =
  let node = node "reflexivity." in

  let node_with_select_already_focused_repr =
    Syntax_node.add_goal_selector node Goal_select_view.SelectAlreadyFocused
    |> Result.map Syntax_node.repr
  in

  Alcotest.(
    check
      (result string error_testable)
      "the node with the selector: select_already_focused should be created \
       correctly"
      (Ok "!: reflexivity.") node_with_select_already_focused_repr)

let test_selecting_first_goal_with_goal_select (doc : Doc.t) () : unit =
  let token = Coq.Limits.Token.create () in
  let parsed_document = Rocq_document.parse_document doc |> expect_result_ok in
  let third_node = expect_nth_default 2 parsed_document.elements in

  let state =
    Runner.get_state_before parsed_document third_node token |> expect_result_ok
  in
  let goals_at_state =
    Runner.reified_goals_at_state token state |> expect_result_ok
  in
  let goal_selector : Goal_select_view.t =
    Goal_select_view.SelectList [ Goal_select_view.NthSelector 1 ]
  in

  let selected_goals =
    Goal_select_view.apply_goal_selector_view goal_selector goals_at_state
  in
  let selected_goals_len = Result.map List.length selected_goals in
  let selected_goal_hd =
    Result.map (expect_head ~context:"Expected non-empty list") selected_goals
  in

  let expected_goal = expect_nth_default 0 goals_at_state in
  Alcotest.(
    check
      (result int error_testable)
      "Only one goal should have been selected." (Ok 1) selected_goals_len);

  Alcotest.(
    check
      (result reified_goal_testable error_testable)
      "The correct goal should be selected" (Ok expected_goal) selected_goal_hd)

let test_selecting_all_goal_with_goal_select (doc : Doc.t) () : unit =
  let token = Coq.Limits.Token.create () in
  let parsed_document = Rocq_document.parse_document doc |> expect_result_ok in
  let fith_node = expect_nth_default 4 parsed_document.elements in

  let state =
    Runner.get_state_before parsed_document fith_node token |> expect_result_ok
  in
  let goals_at_state =
    Runner.reified_goals_at_state token state |> expect_result_ok
  in

  let goal_selector : Goal_select_view.t = Goal_select_view.SelectAll in

  let selected_goals =
    Goal_select_view.apply_goal_selector_view goal_selector goals_at_state
  in
  let selected_goals_len = Result.map List.length selected_goals in

  let expected_goals = goals_at_state in

  Alcotest.(
    check
      (result int error_testable)
      "Three goals should have been selected." (Ok 3) selected_goals_len);

  Alcotest.(
    check
      (result (list reified_goal_testable) error_testable)
      "All goals should be selected in order" (Ok expected_goals) selected_goals)

let test_detecting_proof_with (_ : Doc.t) () : unit =
  let node = node ~start:Code_point.origin "Proof with easy." in

  let is_node_proof_with = Syntax_node.is_proof_with node in
  Alcotest.(
    check bool "The node should be detected as a \"Proof with\"" true
      is_node_proof_with)

let test_not_detecting_simple_proof_command_with_proof_with (_ : Doc.t) () :
    unit =
  let node = node ~start:Code_point.origin "Proof." in

  let is_node_proof_with = Syntax_node.is_proof_with node in
  Alcotest.(
    check bool "The node should not have been detected as a \"Proof with\""
      false is_node_proof_with)

let test_of_coq_ast_in_state (doc : Doc.t) () =
  let parsed_doc = Rocq_document.parse_document doc |> expect_result_ok in
  let token = Coq.Limits.Token.create () in
  let lemma_node =
    List.find_opt
      (fun n ->
        String.starts_with ~prefix:"Lemma state_printer_notation"
          (Syntax_node.repr n))
      parsed_doc.elements
  in
  let lemma_node =
    expect_some ~context:"The notation-state lemma should be present" lemma_node
  in
  let ast =
    expect_result_ok ~context:"The lemma should have a vernacular kind"
      (Syntax_node.expect_vernacular lemma_node)
  in
  let st =
    Runner.get_state_before parsed_doc lemma_node token |> expect_result_ok
  in
  let new_node =
    Syntax_node.of_coq_ast_in_state ~token ~st ast.v lemma_node.range.start
    |> expect_result_ok
  in
  Alcotest.(check string)
    "prints lemma in local notation state"
    (Syntax_node.repr lemma_node)
    (Syntax_node.repr new_node)

let tests =
  [
    test "test_dummy.v" "Check if is_auto detect \"auto.\""
      test_is_auto_simple_auto;
    test "test_dummy.v" "Check if is_auto detect \"auto 3.\""
      test_is_auto_auto_three;
    test "test_dummy.v" "Check that is_auto doesn't detect trivial"
      test_not_is_auto_trivial;
    test "test_dummy.v" "Check that is_auto doesn't detect eauto"
      test_not_is_auto_eauto;
    test "test_dummy.v" "Check that is_auto doesn't detect composed auto"
      test_not_is_auto_composed;
    test "test_dummy.v" "Check if is_exists detect \"exists X.\""
      test_is_exists_simple;
    test "test_dummy.v" "Check that is_exists doesn't detect eexists"
      test_not_is_exists_eexists;
    test "test_dummy.v" "Check that is_intros detect \"intros.\""
      test_is_intros_simple;
    test "test_dummy.v" "Check that is_intros detect \"intros A B C.\""
      test_is_intros_with_params;
    test "test_dummy.v" "Check that is_intros detect \"intros [A | B].\""
      test_is_intros_with_intro_pattern;
    test "test_dummy.v" "Check that is_intros detect \"intros A B C [D | E].\""
      test_is_intros_with_nested_intro_pattern;
    test "test_dummy.v" "Check if reformat keep the same id"
      test_reformat_keep_id;
    test "test_dummy.v" "test creating a simple node without error"
      test_creating_valid_syntax_node_from_string;
    test "test_dummy.v" "test creating an invalid node"
      test_creating_invalid_syntax_node_from_string;
    test "test_dummy.v" "test creating a proof with no nodes"
      test_creating_invalid_proof_not_enough_nodes_zero;
    test "test_dummy.v" "test creating a proof with an invalid starting node"
      test_creating_a_proof_invalid_starting_node;
    test "test_dummy.v" "test creating a proof with an invalid ending node"
      test_creating_a_proof_invalid_closing_node;
    test "test_dummy.v" "test creating a then b from AST (a;b)"
      test_creating_simple_a_then_b;
    test "test_dummy.v" "test creating a then b from ambiguous expression"
      test_creating_a_then_b_assert_by;
    test "test_dummy.v" "test creating a thens b from AST (a;[b])"
      test_creating_simple_a_thens_b;
    test "test_dummy.v" "test creating a thens nothing"
      test_creating_a_thens_nothing;
    test "test_dummy.v" "test getting a Goal_select_view.t from all:tactic"
      test_get_goal_select_all;
    test "test_dummy.v" "test getting a Goal_select_view from n:tactic"
      test_goal_select_nth_selector;
    test "test_dummy.v" "test getting a Goal_select_view from a,b:tactic"
      test_goal_select_single_range;
    test "test_dummy.v" "test getting a Goal_select_view from a-b,c-d:tactic"
      test_goal_select_multiple_selector;
    test "test_dummy.v" "test dropping a goal selector from a tactic"
      test_drop_goal_selector_nth;
    test "test_dummy.v" "test adding the goal selector: SelectAlreadyFocused"
      test_creating_select_already_focused;
    test "ex_goal_selecting_one.v"
      "test applying a single Goal_select_view to a list of goals"
      test_selecting_first_goal_with_goal_select;
    test "ex_goal_selecting_all.v"
      "test apply an all selecting Goal_select_view to a list of goals"
      test_selecting_all_goal_with_goal_select;
    test "test_dummy.v" "test checking if detecting \"Proof with\" is correct"
      test_detecting_proof_with;
    test "test_dummy.v"
      "test checking if detecting Proof with doesnt detect normal Proof \
       commands"
      test_not_detecting_simple_proof_command_with_proof_with;
    test "ex_rename_definition_notation_state.v"
      "test creating a syntax node that depends on the state"
      test_of_coq_ast_in_state;
  ]
