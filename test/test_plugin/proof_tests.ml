open Ditto
open Fleche
open Ditto_test_support.Test_support
open Test_case

let test_proof_parsing_ex2 (doc : Doc.t) () : unit =
  check_proof_statuses [ Proof.Proved ] doc ()

let test_parsing_admit (doc : Doc.t) () : unit =
  check_proof_statuses [ Proof.Admitted ] doc ()

let test_parsing_defined (doc : Doc.t) () : unit =
  check_proof_statuses [ Proof.Proved ] doc ()

let test_parsing_function (doc : Doc.t) () : unit =
  check_proof_statuses [ Proof.Proved ] doc ()

let test_parsing_abort1 (doc : Doc.t) () : unit =
  check_proof_statuses [ Proof.Aborted ] doc ()

let test_parsing_abort2 (doc : Doc.t) () : unit =
  check_proof_statuses [ Proof.Aborted; Proof.Proved ] doc ()

let test_parsing_instance (doc : Doc.t) () : unit =
  check_proof_statuses [ Proof.Proved ] doc ()

let test_parsing_unicode (doc : Doc.t) () : unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let proofs = expect_result_ok (Rocq_document.get_proofs doc) in
  Alcotest.(check int)
    "The wrong number of proofs was parsed." 1 (List.length proofs);
  let first_proof = expect_head ~context:"Expected non-empty list" proofs in
  let first_proof_status = Proof.status first_proof in
  let proof_prop = first_proof.opening in
  Alcotest.(check proof_status_testable)
    "The proof should be proved" Proof.Proved first_proof_status;

  Alcotest.(check string)
    "The proof prop should be the following: "
    "Lemma demo : forall P Q: Prop, P ∧ Q → Q ∧ P."
    (Syntax_node.repr proof_prop)

let test_proof_parsing_name_and_steps_ex2 (doc : Doc.t) () : unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let proof =
    expect_head ~context:"Expected non-empty list"
      (expect_result_ok (Rocq_document.get_proofs doc))
  in
  let proof_name =
    Proof.get_proof_name proof |> Option.map Names.Id.to_string
  in

  Alcotest.(check (option string))
    "The proof name should be modus ponens" (Some "modus_ponens") proof_name;
  Alcotest.(check int)
    "The proof should have 7 steps (including Proof. and Qed.)" 7
    (List.length (Proof.all_nodes proof));
  Alcotest.(check string)
    "The proof expression is wrong."
    "Theorem modus_ponens:\n  forall A B: Prop, A /\\ (A -> B) -> B."
    (Syntax_node.repr proof.opening);
  let proof_steps_normalized =
    (fun (strings : string list) : string list ->
      List.map (fun str -> String.trim str) strings)
      (List.map Syntax_node.repr (Proof.body_and_closing proof))
  in
  Alcotest.(check (list string))
    "The proof should have the following steps."
    [
      "Proof.";
      "intros.";
      "destruct H as [H1 H2].";
      "apply H2.";
      "assumption.";
      "Qed.";
    ]
    proof_steps_normalized

let test_proof_parsing_multiple_proofs_ex3 (doc : Doc.t) () : unit =
  let doc = Rocq_document.parse_document doc |> expect_result_ok in
  let proofs = expect_result_ok (Rocq_document.get_proofs doc) in
  Alcotest.(check int)
    "The wrong number of proofs was parsed" 2 (List.length proofs);
  let proof_names =
    List.filter_map
      (fun p -> Proof.get_proof_name p |> Option.map Names.Id.to_string)
      proofs
  in
  Alcotest.(check (list string))
    "One or more proof does't have the correct name"
    [ "and_split"; "and_split_bis" ]
    proof_names;
  ()

let tests =
  [
    test "ex_parsing2.v" "test parsing basic proof properties ex 2"
      test_proof_parsing_ex2;
    test "ex_admit.v" "test parsing admitted proof" test_parsing_admit;
    test "ex_definition1.v" "test parsing defined proof" test_parsing_defined;
    test "ex_function1.v" "test parsing function proof" test_parsing_function;
    test "ex_abort1.v" "test parsing aborted proof 1" test_parsing_abort1;
    test "ex_abort2.v" "test parsing aborted proof 2" test_parsing_abort2;
    test "ex_instance1.v" "test parsing an instance proof" test_parsing_instance;
    test "ex_unicode.v" "test parsing a file containing Unicode"
      test_parsing_unicode;
    test "ex_parsing2.v" "Check proof name and steps"
      test_proof_parsing_name_and_steps_ex2;
    test "ex_parsing3.v" "Check names of two proofs"
      test_proof_parsing_multiple_proofs_ex3;
  ]
