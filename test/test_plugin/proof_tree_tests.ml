open Fleche
open Ditto
open Ditto.Syntax_node
open Ditto_test_support.Test_support
open Test_case

let test_count_goals_simple_proof_without_focus (doc : Doc.t) () : unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let token = Coq.Limits.Token.create () in

  let steps_with_goalcount =
    Runner.proof_steps_with_goalcount token doc.root_state doc.elements
    |> expect_result_ok
  in
  let repr_with_goalcount =
    List.map
      (fun (_, step, goal_count) -> (repr step, goal_count))
      steps_with_goalcount
  in

  let expected =
    [
      ("Theorem th: forall n : nat, n + 0 = n.", 1);
      ("Proof.", 1);
      ("intros.", 1);
      ("induction n.", 2);
      ("reflexivity.", 1);
      ("simpl.", 1);
      ("rewrite IHn.", 1);
      ("reflexivity.", 0);
      ("Qed.", 0);
    ]
  in

  Alcotest.(
    check
      (list (pair string int))
      "The two lists should be the same" expected repr_with_goalcount)

let test_count_goals_proof_with_bullets_without_focus (doc : Doc.t) () : unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let token = Coq.Limits.Token.create () in

  let steps_with_goalcount =
    Runner.proof_steps_with_goalcount token doc.root_state doc.elements
    |> expect_result_ok
  in
  let repr_with_goalcount =
    List.map
      (fun (_, step, goal_count) -> (repr step, goal_count))
      steps_with_goalcount
  in

  let expected =
    [
      ("Theorem th: forall n : nat, n * 1 = n.", 1);
      ("Proof.", 1);
      ("intros.", 1);
      ("induction n.", 2);
      ("-", 2);
      ("reflexivity.", 1);
      ("-", 1);
      ("simpl.", 1);
      ("rewrite IHn.", 1);
      ("reflexivity.", 0);
      ("Qed.", 0);
    ]
  in

  Alcotest.(
    check
      (list (pair string int))
      "The two lists should be the same" expected repr_with_goalcount)

let test_count_goals_proof_with_brackets_without_focus (doc : Doc.t) () : unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let token = Coq.Limits.Token.create () in
  let first_proof =
    Rocq_document.get_proofs doc
    |> expect_result_ok
    |> expect_head ~context:"Expected non-empty list"
  in

  let state =
    Runner.get_state_before doc first_proof.opening token |> expect_result_ok
  in

  let steps_with_goalcount =
    Runner.proof_steps_with_goalcount token state (Proof.all_nodes first_proof)
    |> expect_result_ok
  in
  let repr_with_goalcount =
    List.map
      (fun (_, step, goal_count) -> (repr step, goal_count))
      steps_with_goalcount
  in

  let expected =
    [
      ("Theorem fact_pos : forall n : nat, n! > 0.", 1);
      ("Proof.", 1);
      ("induction n.", 2);
      ("{", 2);
      ("simpl.", 2);
      ("lia.", 1);
      ("}", 1);
      ("{", 1);
      ("simpl.", 1);
      ("lia.", 0);
      ("}", 0);
      ("Qed.", 0);
    ]
  in

  Alcotest.(
    check
      (list (pair string int))
      "The two lists should be the same" expected repr_with_goalcount)

let test_count_goals_proof_with_nested_bullets_without_focus (doc : Doc.t) () :
    unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let token = Coq.Limits.Token.create () in
  let first_proof =
    Rocq_document.get_proofs doc
    |> expect_result_ok
    |> expect_head ~context:"Expected non-empty list"
  in

  let state =
    Runner.get_state_before doc first_proof.opening token |> expect_result_ok
  in

  let steps_with_goalcount =
    Runner.proof_steps_with_goalcount token state (Proof.all_nodes first_proof)
    |> expect_result_ok
  in
  let repr_with_goalcount =
    List.map
      (fun (_, step, goal_count) -> (repr step, goal_count))
      steps_with_goalcount
  in
  let expected =
    [
      ("Goal (1=1 /\\ 2=2) /\\ 3=3.", 1);
      ("Proof.", 1);
      ("split.", 2);
      ("-", 2);
      ("split.", 3);
      ("+", 3);
      ("trivial.", 2);
      ("+", 2);
      ("trivial.", 1);
      ("-", 1);
      ("trivial.", 0);
      ("Qed.", 0);
    ]
  in

  Alcotest.(
    check
      (list (pair string int))
      "The two lists should be the same" expected repr_with_goalcount)

let test_count_goals_proof_with_brackets_bullets_without_focus (doc : Doc.t) ()
    : unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let token = Coq.Limits.Token.create () in
  let first_proof =
    Rocq_document.get_proofs doc
    |> expect_result_ok
    |> expect_head ~context:"Expected non-empty list"
  in

  let state =
    Runner.get_state_before doc first_proof.opening token |> expect_result_ok
  in

  let steps_with_goalcount =
    Runner.proof_steps_with_goalcount token state (Proof.all_nodes first_proof)
    |> expect_result_ok
  in
  let repr_with_goalcount =
    List.map
      (fun (_, step, goal_count) -> (repr step, goal_count))
      steps_with_goalcount
  in
  let expected =
    [
      ("Theorem fact_pos : forall n : nat, n! > 0.", 1);
      ("Proof.", 1);
      ("induction n.", 2);
      ("-", 2);
      ("{", 2);
      ("simpl.", 2);
      ("lia.", 1);
      ("}", 1);
      ("-", 1);
      ("{", 1);
      ("simpl.", 1);
      ("lia.", 0);
      ("}", 0);
      ("Qed.", 0);
    ]
  in

  Alcotest.(
    check
      (list (pair string int))
      "The two lists should be the same" expected repr_with_goalcount)

let test_parse_simple_proof_to_proof_tree (doc : Doc.t) () : unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in

  let first_proof =
    Rocq_document.get_proofs doc
    |> expect_result_ok
    |> expect_head ~context:"Expected non-empty list"
  in

  let proof_tree = Proof_tree.treeify_proof doc first_proof in

  let proof_tree_sexp =
    Result.map (Nary_tree.sexp_of sexp_of_syntax_node) proof_tree
  in

  let expected_tree =
    [%sexp
      "Theorem th: forall n : nat, n + 0 = n.",
      [
        ( "Proof.",
          [
            ( "intros.",
              [
                ( "induction n.",
                  [
                    ("reflexivity.", []);
                    [
                      "simpl.";
                      [
                        ("rewrite IHn.", [ ("reflexivity.", [ ("Qed.", []) ]) ]);
                      ];
                    ];
                  ] );
              ] );
          ] );
      ]]
  in
  Alcotest.(
    check
      (result sexp_testable error_testable)
      "Tree should match the expected tree" (Ok expected_tree) proof_tree_sexp)

let test_parse_proof_with_bullets_to_proof_tree (doc : Doc.t) () : unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in

  let first_proof =
    Rocq_document.get_proofs doc
    |> expect_result_ok
    |> expect_head ~context:"Expected non-empty list"
  in

  let proof_tree = Proof_tree.treeify_proof doc first_proof in

  let proof_tree_sexp =
    Result.map (Nary_tree.sexp_of sexp_of_syntax_node) proof_tree
  in

  let expected_tree =
    [%sexp
      "Theorem th: forall n : nat, n * 1 = n.",
      [
        ( "Proof.",
          [
            ( "intros.",
              [
                ( "induction n.",
                  [
                    ("-", [ ("reflexivity.", []) ]);
                    ( "-",
                      [
                        ( "simpl.",
                          [
                            ( "rewrite IHn.",
                              [ ("reflexivity.", [ ("Qed.", []) ]) ] );
                          ] );
                      ] );
                  ] );
              ] );
          ] );
      ]]
  in

  print_tree expected_tree;

  Alcotest.(
    check
      (result sexp_testable error_testable)
      "Tree should match the expected tree" (Ok expected_tree) proof_tree_sexp)

let tests =
  [
    test "ex_proof_tree1.v"
      "test counting the goals of each steps of a simple proof"
      test_count_goals_simple_proof_without_focus;
    test "ex_proof_tree2.v"
      "test counting the goals of each steps of a proof with bullets"
      test_count_goals_proof_with_bullets_without_focus;
    test "ex_proof_with_brackets.v"
      "test counting the goals of a proof with brackets"
      test_count_goals_proof_with_brackets_without_focus;
    test "ex_proof_brackets_bullets.v"
      "test counting the goals of a proof with brackets and bullets"
      test_count_goals_proof_with_brackets_bullets_without_focus;
    test "ex_proof_nested_bullets.v"
      "test counting the goals of a proof with nested bullets"
      test_count_goals_proof_with_nested_bullets_without_focus;
    test "ex_proof_tree1.v" "test creating a simple proof tree"
      test_parse_simple_proof_to_proof_tree;
    test "ex_proof_tree2.v" "test creating a proof tree with bullets"
      test_parse_proof_with_bullets_to_proof_tree;
  ]
