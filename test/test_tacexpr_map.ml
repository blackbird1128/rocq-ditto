open Ditto
open Ditto_test_support.Test_support
open Ltac_plugin
open Tacexpr_map

let intros =
  CAst.make
    (Tacexpr.TacAtom
       (TacIntroPattern (false, [ CAst.make (Tactypes.IntroForthcoming false) ])))

let message (msg : string) = CAst.make (Tacexpr.TacId [ MsgString msg ])

(* idtac "msg" *)
let a = message "A"
let b = message "B"
let c = message "C"
let d = message "D"
let e = message "E"
let f = message "F"
let idtac = Tacexpr.TacId [] |> CAst.make
let tac_then a b = Tacexpr.TacThen (a, b) |> CAst.make
let tac_thens a l = Tacexpr.TacThens (a, l) |> CAst.make

let thens3parts (t : Tacexpr.raw_tactic_expr)
    (first : Tacexpr.raw_tactic_expr array) (middle : Tacexpr.raw_tactic_expr)
    (last : Tacexpr.raw_tactic_expr array) =
  Tacexpr.TacThens3parts (t, first, middle, last) |> CAst.make

let test_simplify_a_then_idtac () =
  Alcotest.(check raw_tactic_expr_testable)
    "result doesn't have the expected shape" intros
    (simplify (tac_then intros idtac))

let test_simplify_idtac_then_a () =
  Alcotest.(check raw_tactic_expr_testable)
    "result doesn't have the expected shape" intros
    (simplify (tac_then idtac intros))

let test_simplify_tac_thens_all_empty () =
  let input = tac_thens intros [ idtac; idtac; idtac ] in
  Alcotest.(check raw_tactic_expr_testable)
    "result doesn't have the expected shape" intros (simplify input)

let test_prefix_before_a_then_b_a () =
  let expr = tac_then a b in
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape" (Some idtac)
    (Tacexpr_map.prefix_before ~eq:( = ) ~target:a expr)

let test_prefix_before_a_then_b_b () =
  let expr = tac_then a b in
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape" (Some a)
    (Tacexpr_map.prefix_before ~eq:( = ) ~target:b expr)

let test_prefix_before_a_thens_bcd_first () =
  let expr = tac_thens a [ b; c; d ] in
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape" (Some a)
    (Tacexpr_map.prefix_before ~eq:( = ) ~target:b expr)

let test_prefix_before_a_thens_bcd_second () =
  let expr = tac_thens a [ b; c; d ] in
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape" (Some a)
    (Tacexpr_map.prefix_before ~eq:( = ) ~target:c expr)

let test_prefix_including_a_then_b_a () =
  let expr = tac_then a b in
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape" (Some a)
    (Tacexpr_map.prefix_including ~eq:( = ) ~target:a expr)

let test_prefix_including_a_then_b_b () =
  let expr = tac_then a b in
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape"
    (Some (tac_then a b))
    (Tacexpr_map.prefix_including ~eq:( = ) ~target:b expr)

let thens3parts_expr = thens3parts a [| b; c |] d [| e; f |]

let test_prefix_before_thens3_part_a () =
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape" (Some idtac)
    (Tacexpr_map.prefix_before ~eq:( = ) ~target:a thens3parts_expr)

let test_prefix_before_thens3_part_b () =
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape" (Some a)
    (Tacexpr_map.prefix_before ~eq:( = ) ~target:b thens3parts_expr)

let test_prefix_before_thens3_part_c () =
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape" (Some a)
    (Tacexpr_map.prefix_before ~eq:( = ) ~target:c thens3parts_expr)

let test_prefix_before_thens3_part_d () =
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape" (Some a)
    (Tacexpr_map.prefix_before ~eq:( = ) ~target:d thens3parts_expr)

let test_prefix_before_thens3_part_e () =
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape" (Some a)
    (Tacexpr_map.prefix_before ~eq:( = ) ~target:e thens3parts_expr)

let test_prefix_before_thens3_part_f () =
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape" (Some a)
    (Tacexpr_map.prefix_before ~eq:( = ) ~target:f thens3parts_expr)

let test_prefix_including_thens3_part_a () =
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape" (Some a)
    (Tacexpr_map.prefix_including ~eq:( = ) ~target:a thens3parts_expr)

let test_prefix_including_thens3_part_b () =
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape"
    (Some (thens3parts a [| b; idtac |] idtac [| idtac; idtac |]))
    (Tacexpr_map.prefix_including ~eq:( = ) ~target:b thens3parts_expr)

let test_prefix_including_thens3_part_c () =
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape"
    (Some (thens3parts a [| idtac; c |] idtac [| idtac; idtac |]))
    (Tacexpr_map.prefix_including ~eq:( = ) ~target:c thens3parts_expr)

let test_prefix_including_thens3_part_d () =
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape"
    (Some (thens3parts a [| idtac; idtac |] d [| idtac; idtac |]))
    (Tacexpr_map.prefix_including ~eq:( = ) ~target:d thens3parts_expr)

let test_prefix_including_thens3_part_e () =
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape"
    (Some (thens3parts a [| idtac; idtac |] idtac [| e; idtac |]))
    (Tacexpr_map.prefix_including ~eq:( = ) ~target:e thens3parts_expr)

let test_prefix_including_thens3_part_f () =
  Alcotest.(check (option raw_tactic_expr_testable))
    "result doesn't have the expected shape"
    (Some (thens3parts a [| idtac; idtac |] idtac [| idtac; f |]))
    (Tacexpr_map.prefix_including ~eq:( = ) ~target:f thens3parts_expr)

let () =
  Alcotest.run "Tacexpr_map"
    [
      ( "simplify",
        [
          Alcotest.test_case "simplify correctly simplify a; idtac." `Quick
            test_simplify_a_then_idtac;
          Alcotest.test_case "simplify correctly simplify idtac; a" `Quick
            test_simplify_idtac_then_a;
          Alcotest.test_case
            "simplify correctly simplify a; [idtac; idtac; idtac]" `Quick
            test_simplify_tac_thens_all_empty;
        ] );
      ( "prefix construction",
        [
          Alcotest.test_case "the prefix before a of a;b is idtac" `Quick
            test_prefix_before_a_then_b_a;
          Alcotest.test_case "the prefix before b of a;b is a" `Quick
            test_prefix_before_a_then_b_b;
          Alcotest.test_case "the prefix before b of a;[b|c|d] is a" `Quick
            test_prefix_before_a_thens_bcd_first;
          Alcotest.test_case "the prefix before c of a;[b|c|d] is a" `Quick
            test_prefix_before_a_thens_bcd_second;
          Alcotest.test_case "the prefix including a of a;b is a" `Quick
            test_prefix_including_a_then_b_a;
          Alcotest.test_case "the prefix including b of a;b is a;b" `Quick
            test_prefix_including_a_then_b_b;
          Alcotest.test_case
            "the prefix before a of a; [b | c | d.. | e | f] is idtac" `Quick
            test_prefix_before_thens3_part_a;
          Alcotest.test_case
            "the prefix before b of a; [b | c | d.. | e | f] is a" `Quick
            test_prefix_before_thens3_part_b;
          Alcotest.test_case
            "the prefix before c of a; [b | c | d.. | e | f] is a" `Quick
            test_prefix_before_thens3_part_c;
          Alcotest.test_case
            "the prefix before d of a; [b | c | d.. | e | f] is a" `Quick
            test_prefix_before_thens3_part_d;
          Alcotest.test_case
            "the prefix before e of a; [b | c | d.. | e | f] is a" `Quick
            test_prefix_before_thens3_part_e;
          Alcotest.test_case
            "the prefix before f of a; [b | c | d.. | e | f] is a" `Quick
            test_prefix_before_thens3_part_f;
          Alcotest.test_case
            "the prefix including a of a; [b | c | d.. | e | f]" `Quick
            test_prefix_including_thens3_part_a;
          Alcotest.test_case
            "the prefix including b of a; [b | c | d.. | e | f]" `Quick
            test_prefix_including_thens3_part_b;
          Alcotest.test_case
            "the prefix including c of a; [b | c | d.. | e | f]" `Quick
            test_prefix_including_thens3_part_c;
          Alcotest.test_case
            "the prefix including d of a; [b | c | d.. | e | f]" `Quick
            test_prefix_including_thens3_part_d;
          Alcotest.test_case
            "the prefix including e of a; [b | c | d.. | e | f]" `Quick
            test_prefix_including_thens3_part_e;
          Alcotest.test_case
            "the prefix including f of a; [b | c | d.. | e | f]" `Quick
            test_prefix_including_thens3_part_f;
        ] );
    ]
