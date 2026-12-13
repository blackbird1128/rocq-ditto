open Ditto
open Ditto_test_support.Test_support
open Test_case

let check_comments expected doc () =
  let doc = parse_document doc in
  let actual =
    doc.elements
    |> List.filter Syntax_node.is_comment
    |> List.map Syntax_node.repr
  in
  Alcotest.(check (list string)) "Parsed comments" expected actual

let check_node_counts ~comments ~others doc () =
  let doc = parse_document doc in
  let comment_nodes, other_nodes =
    List.partition Syntax_node.is_comment doc.elements
  in
  Alcotest.(check int) "Number of comments" comments (List.length comment_nodes);
  Alcotest.(check int) "Number of other nodes" others (List.length other_nodes)

let test_single_comment doc () =
  let doc = parse_document doc in
  Alcotest.(check int) "Number of nodes" 1 (List.length doc.elements);
  let node = expect_head ~context:"Expected a comment" doc.elements in
  Alcotest.(check string)
    "Comment representation" "(* single comment *)" (Syntax_node.repr node);
  Alcotest.(check bool) "Node is a comment" true (Syntax_node.is_comment node)

let tests =
  [
    test "ex_parsing1.v" "Parse a single command"
      (check_parsing [ "Compute 1 + 1." ]);
    test "ex_parsing2.v" "Parse a theorem and its proof"
      (check_parsing
         [
           "Theorem modus_ponens:\n  forall A B: Prop, A /\\ (A -> B) -> B.";
           "Proof.";
           "intros.";
           "destruct H as [H1 H2].";
           "apply H2.";
           "assumption.";
           "Qed.";
         ]);
    test "ex_parsing4.v" "Parse a single comment" test_single_comment;
    test "ex_parsing5.v" "Parse multiple complex comments"
      (check_node_counts ~comments:5 ~others:7);
    test "ex_parsing6.v" "Parse embedded comments"
      (check_comments
         [ "(* in the same line comment *)"; "(* classical comment *)" ]);
    test "ex_parsing7.v" "Parse unusual comments"
      (check_comments [ "(*in the same line comment*)"; "(**weird comment*)" ]);
    test "not_parsing_in_star_as_comment.v"
      "Do not interpret a star followed by a parenthesis as a comment"
      (check_node_counts ~comments:0 ~others:8);
  ]
