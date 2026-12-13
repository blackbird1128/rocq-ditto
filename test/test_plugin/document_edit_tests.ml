open Ditto
open Fleche
open Ditto_test_support.Test_support
open Test_case

let test_searching_node (doc : Doc.t) () : unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let first_node_id =
    (expect_head ~context:"Expected non-empty list" doc.elements).id
  in
  let node_compute = Rocq_document.element_with_id_opt first_node_id doc in
  let node_compute_id =
    Option.map (fun (node : Syntax_node.t) -> node.id) node_compute
  in
  Alcotest.(check (option uuidm_testable))
    "Item with the wrong id was retrieved" (Some first_node_id) node_compute_id;
  Alcotest.(check (option string))
    "The wrong repr was retrieved" (Some "Compute 1.")
    (Option.map Syntax_node.repr node_compute);
  let absurd_node = Rocq_document.element_with_id_opt (Unique_id.uuid ()) doc in
  Alcotest.(check (option uuidm_testable))
    "No element should be retrieved" None
    (Option.map (fun (x : Syntax_node.t) -> x.id) absurd_node)

let test_id_assign_document (doc : Doc.t) () : unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let nodes_ids = List.map (fun (x : Syntax_node.t) -> x.id) doc.elements in
  check_list_unique ~eq:Uuidm.equal ~pp:Uuidm.pp nodes_ids

let test_removing_and_leaving_blank (doc : Doc.t) () : unit =
  remove_node_test ~remove_method:LeaveBlank 3 doc ()

let test_removing_and_leaving_blank_multiple_line_nodes (doc : Doc.t) () : unit
    =
  remove_node_test ~remove_method:LeaveBlank 1 doc ()

let test_removing_and_leaving_blank_middle_of_line (doc : Doc.t) () : unit =
  remove_node_test ~remove_method:LeaveBlank 4 doc ()

let test_removing_only_node_on_line (doc : Doc.t) () : unit =
  remove_node_test ~remove_method:ShiftNode 0 doc ()

let test_removing_multiple_line_node (doc : Doc.t) () : unit =
  remove_node_test ~remove_method:ShiftNode 1 doc ()

let test_removing_node_middle_of_line (doc : Doc.t) () : unit =
  remove_node_test ~remove_method:ShiftNode 1 doc ()

let test_removing_node_with_one_node_left_same_line (doc : Doc.t) () : unit =
  remove_node_test ~remove_method:ShiftNode 4 doc ()

let test_adding_node_on_empty_line (doc : Doc.t) () : unit =
  let start_point = point ~line:1 ~char:0 in
  let node = node ~start:start_point "Compute 2." in
  add_node_test ~shift_method:ShiftVertically node doc ()

let test_adding_node_before_busy_line (doc : Doc.t) () : unit =
  let start_point = point ~line:1 ~char:0 in
  let node = node ~start:start_point "Compute 2." in
  add_node_test ~shift_method:ShiftVertically node doc ()

let test_adding_multiple_line_node (doc : Doc.t) () : unit =
  let start_point = point ~line:2 ~char:0 in
  let node = node ~start:start_point "Compute 1\n        +\n        1." in
  add_node_test ~shift_method:ShiftVertically node doc ()

let test_adding_node_between (doc : Doc.t) () : unit =
  let start_point = point ~line:1 ~char:11 in
  let node = node ~start:start_point "Compute 2." in
  add_node_test ~shift_method:ShiftHorizontally node doc ()

let test_adding_collision_next_line (doc : Doc.t) () : unit =
  let start_point = point ~line:2 ~char:0 in
  let node = node ~start:start_point "Compute 1\n+\n1." in

  add_node_test ~shift_method:ShiftVertically node doc ()

let test_adding_node_colliding_many (doc : Doc.t) () : unit =
  let start_point = point ~line:6 ~char:2 in
  let node = node ~start:start_point "Compute 1 +\n  2 + 3 + 4\n  + 5 + 6." in

  add_node_test ~shift_method:ShiftVertically node doc ()

let test_replacing_single_node_on_line (doc : Doc.t) () : unit =
  let start_point = point ~line:2 ~char:0 in
  let node = node ~start:start_point "Compute 42." in
  replace_node_test 1 node doc ()

let test_replacing_first_node_on_line (doc : Doc.t) () : unit =
  let start_point = point ~line:2 ~char:0 in
  let node = node ~start:start_point "Compute 123." in

  replace_node_test 1 node doc ()

let test_replacing_node_in_middle_of_line (doc : Doc.t) () : unit =
  let start_point = point ~line:2 ~char:11 in
  let node = node ~start:start_point "Compute 123456." in

  replace_node_test 2 node doc ()

let test_replacing_node_end_of_line (doc : Doc.t) () : unit =
  let start_point = point ~line:2 ~char:22 in
  let node = node ~start:start_point "Compute 12345." in
  replace_node_test 3 node doc ()

let test_replacing_smaller_node_with_bigger_node (doc : Doc.t) () : unit =
  let start_point = point ~line:1 ~char:0 in
  let node =
    node ~start:start_point "Theorem th : forall n : nat,\nn + 0 = n."
  in
  replace_node_test 0 node doc ()

let test_replacing_bigger_node_with_smaller_node (doc : Doc.t) () : unit =
  let start_point = point ~line:1 ~char:0 in
  let node =
    node ~start:start_point "Theorem th : forall n : nat, n + 0 = n."
  in
  replace_node_test 0 node doc ()

let test_replacing_block_by_other_block (doc : Doc.t) () : unit =
  let uri_str = Lang.LUri.File.to_string_uri doc.uri in
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let parsed_target = get_target uri_str in

  let start_point = point ~line:16 ~char:0 in

  let node =
    node ~start:start_point
      "Lemma l4_19_stdlib :\n\
      \  forall A B C C' : Point,\n\
      \  Bet A C B -> Cong A C A C' -> Cong B C B C' ->\n\
      \  C = C'."
  in

  let first_proof =
    Rocq_document.get_proofs doc
    |> expect_result_ok
    |> expect_head ~context:"Expected non-empty list"
  in
  let thm_id = first_proof.opening.id in

  let new_doc = Rocq_document.replace_node thm_id node doc in
  let new_doc_res = Result.map document_to_range_representation_pairs new_doc in

  Alcotest.(check (result (list (pair string range_testable)) error_testable))
    "The two list should be the same " (Ok parsed_target) new_doc_res

let test_attach_node_after_end_doc (doc : Doc.t) () : unit =
  let uri_str = Lang.LUri.File.to_string_uri doc.uri in
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let parsed_target = get_target uri_str in

  let node = node "Compute 1." in
  let last_node =
    List_utils.last doc.elements |> expect_some ~context:"Expected Some"
  in
  let attach_step = Transforming_step.Attach (node, LineAfter, last_node.id) in

  let new_doc = Rocq_document.apply_transformation_step attach_step doc in
  let new_doc_res = Result.map document_to_range_representation_pairs new_doc in

  Alcotest.(check (result (list (pair string range_testable)) error_testable))
    "The two list should be the same" (Ok parsed_target) new_doc_res

let test_attach_node_before_node_end (doc : Doc.t) () : unit =
  let uri_str = Lang.LUri.File.to_string_uri doc.uri in
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let parsed_target = get_target uri_str in

  let node = node "Compute 1." in
  let last_node =
    List_utils.last doc.elements |> expect_some ~context:"Expected Some"
  in
  let attach_step = Transforming_step.Attach (node, LineBefore, last_node.id) in

  let new_doc = Rocq_document.apply_transformation_step attach_step doc in
  let new_doc_res = Result.map document_to_range_representation_pairs new_doc in

  Alcotest.(check (result (list (pair string range_testable)) error_testable))
    "The two list should be the same" (Ok parsed_target) new_doc_res

let test_attach_node_same_line_node_end (doc : Doc.t) () : unit =
  let uri_str = Lang.LUri.File.to_string_uri doc.uri in
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let parsed_target = get_target uri_str in

  let node = node "Compute 1." in
  let last_node =
    List_utils.last doc.elements |> expect_some ~context:"Expected Some"
  in
  let attach_step = Transforming_step.Attach (node, SameLine, last_node.id) in

  let new_doc = Rocq_document.apply_transformation_step attach_step doc in
  let new_doc_res = Result.map document_to_range_representation_pairs new_doc in

  Alcotest.(check (result (list (pair string range_testable)) error_testable))
    "The two list should be the same" (Ok parsed_target) new_doc_res

let test_attach_node_line_after_multiline_anchor (doc : Doc.t) () : unit =
  let uri_str = Lang.LUri.File.to_string_uri doc.uri in
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let parsed_target = get_target uri_str in

  let node = node "Compute 2." in

  let first_node =
    List_utils.head_opt doc.elements |> expect_some ~context:"Expected Some"
  in

  let attach_step = Transforming_step.Attach (node, LineAfter, first_node.id) in

  let new_doc = Rocq_document.apply_transformation_step attach_step doc in

  let new_doc_res = Result.map document_to_range_representation_pairs new_doc in

  Alcotest.(check (result (list (pair string range_testable)) error_testable))
    "The two list should be the same" (Ok parsed_target) new_doc_res

let tests =
  [
    test "ex_id_assign1.v"
      "test that node are uniquely assigned an ID in the document"
      test_id_assign_document;
    test "ex_id_assign2.v"
      "test that node are uniquely assigned an ID in a simple proof"
      test_id_assign_document;
    test "ex_id_assign3.v"
      "test that node are uniquely assigned an ID with comments"
      test_id_assign_document;
    test "ex_removing1.v" "test removing only node on a line"
      test_removing_only_node_on_line;
    test "ex_removing2.v" "test removing a node spanning multiple lines"
      test_removing_multiple_line_node;
    test "ex_removing3.v" "test removing a node in the middle of a line"
      test_removing_node_middle_of_line;
    test "ex_removing4.v" "test removing a node on the right of a line"
      test_removing_node_with_one_node_left_same_line;
    test "ex_removing_and_leaving_blank1.v"
      "test removing a node and leaving blank" test_removing_and_leaving_blank;
    test "ex_removing_and_leaving_blank2.v"
      "test removing a multi-lines node and leave it blank"
      test_removing_and_leaving_blank_multiple_line_nodes;
    test "ex_removing_and_leaving_blank3.v"
      "test removing a node and leaving a blank in the middle of a line"
      test_removing_and_leaving_blank_middle_of_line;
    test "ex_adding1.v" "test searching node" test_searching_node;
    test "ex_adding1.v" "test adding new nodes on an empty line"
      test_adding_node_on_empty_line;
    test "ex_adding2.v" "test adding new node on a filled line"
      test_adding_node_before_busy_line;
    test "ex_adding3.v" "test adding a new node spanning multiple lines"
      test_adding_multiple_line_node;
    test "ex_adding4.v" "test adding a node between two nodes on the same line"
      test_adding_node_between;
    test "ex_adding5.v" "test adding a node that will collide on another line"
      test_adding_collision_next_line;
    test "ex_adding6.v" "test adding a node that will collide with many nodes"
      test_adding_node_colliding_many;
    test "ex_replacing1.v" "test replacing the single node on one line"
      test_replacing_single_node_on_line;
    test "ex_replacing2.v" "test replacing the first node on one line"
      test_replacing_first_node_on_line;
    test "ex_replacing3.v" "test replacing a node in the middle of a line"
      test_replacing_node_in_middle_of_line;
    test "ex_replacing4.v" "test replacing a node with some spaces after"
      test_replacing_node_end_of_line;
    test "ex_replacing5.v" "test replacing a node with a bigger node"
      test_replacing_smaller_node_with_bigger_node;
    test "ex_replacing6.v" "test replacing a node with a smaller node"
      test_replacing_bigger_node_with_smaller_node;
    test "ex_replacing7.v"
      "test replacing a theorem block with another theorem block"
      test_replacing_block_by_other_block;
    test "ex_attach_line_after_end.v"
      "test attaching a node after the last node" test_attach_node_after_end_doc;
    test "ex_attach_line_before_end.v"
      "test attaching a node before the last node"
      test_attach_node_before_node_end;
    test "ex_attach_same_line_end.v"
      "test attaching a node on the last node's line"
      test_attach_node_same_line_node_end;
    (* test "ex_attach_line_after_multiline_anchor.v" "test attaching a node on the line after a multiline anchor" test_attach_node_line_after_multiline_anchor; *)
  ]
