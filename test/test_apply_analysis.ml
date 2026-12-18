open Ditto
open Ditto_test_support.Test_support
open Constrexpr_utils
open Apply_analysis

let application_argument_testable =
  Alcotest.testable pp_application_argument ( = )

let explicit_argument_testable =
  Alcotest.testable
    (fun fmt (expr, explicitation) ->
      Format.fprintf fmt "(%s, %a)"
        (constrexpr_to_string expr)
        (Format.pp_print_option (fun fmt explicit ->
             Sexplib.Sexp.pp_hum fmt
               (Serlib.Ser_constrexpr.sexp_of_explicitation explicit.CAst.v)))
        explicitation)
    (fun (expr1, explicit1) (expr2, explicit2) ->
      Constrexpr_ops.constr_expr_eq expr1 expr2
      && Option.equal (fun x y -> x.CAst.v = y.CAst.v) explicit1 explicit2)

let c_constr = make_ref "C"
let d_constr = make_ref "D"
let a = Inferred "A"
let b = Inferred "B"
let c = Supplied (make_ref "C")
let d = Supplied (make_ref "D")
let x = Unresolved "X"
let y = Unresolved "Y"

let arguments_result_testable =
  Alcotest.(result (list application_argument_testable) error_testable)

let test_fill_implicit_holes_both_empty () =
  Alcotest.check arguments_result_testable "the result should be empty" (Ok [])
    (fill_implicit_holes [] [])

let test_fill_implicit_holes_bindings_empty () =
  Alcotest.check arguments_result_testable
    "the result should be the same as input"
    (Ok [ a; b ])
    (fill_implicit_holes [ a; b ] [])

let test_fill_implicit_holes_one_to_bind_first () =
  Alcotest.check arguments_result_testable "the result should have (x := c)"
    (Ok [ c; a; y ])
    (fill_implicit_holes [ x; a; y ] [ c_constr ])

let test_fill_implicit_holes_one_to_bind_middle () =
  Alcotest.check arguments_result_testable "the result should have (x := c)"
    (Ok [ a; c; y ])
    (fill_implicit_holes [ a; x; y ] [ c_constr ])

let test_fill_implicit_holes_two_bindings () =
  Alcotest.check arguments_result_testable
    "the result should have (x := c) (y := d)"
    (Ok [ a; c; b; d ])
    (fill_implicit_holes [ a; x; b; y ] [ c_constr; d_constr ])

let test_excess_bindings args bindings () =
  fill_implicit_holes args bindings
  |> expect_error ~context:"more bindings than unresolved arguments"
  |> ignore

(* TODO: rename explicit_arguments *)

let test_explicit_arguments_empty () =
  Alcotest.(check (result (list explicit_argument_testable) error_testable))
    "the result should be empty" (Ok []) (explicit_arguments [])

let test_explicit_arguments_simple () =
  Alcotest.(check (result (list explicit_argument_testable) error_testable))
    "both arguments should be explicit"
    (Ok [ (make_ref "A", None); (make_ref "B", None) ])
    (explicit_arguments [ a; b ])

let test_explicit_arguments_unresolved_first () =
  Alcotest.(check (result (list explicit_argument_testable) error_testable))
    "an unresolved first argument leaves an empty prefix" (Ok [])
    (explicit_arguments [ x; a ])

let test_explicit_arguments_unresolved_last () =
  Alcotest.(check (result (list explicit_argument_testable) error_testable))
    "the prefix includes both inferred and supplied arguments"
    (Ok [ (make_ref "A", None); (c_constr, None) ])
    (explicit_arguments [ a; c; x ])

let test_explicit_arguments_unresolved_middle () =
  Alcotest.(check (result (list explicit_argument_testable) error_testable))
    "the prefix stops at the first unresolved argument"
    (Ok [ (make_ref "A", None) ])
    (explicit_arguments [ a; x; b ])

let test_parse_diagnostic message expected () =
  Alcotest.check arguments_result_testable "parsed application arguments"
    (Ok expected)
    (parse_diagnostic_into_apply_args "lemma" (diagnostic message))

let test_reject_diagnostic message () =
  parse_diagnostic_into_apply_args "lemma" (diagnostic message)
  |> expect_error ~context:message |> ignore

let () =
  Alcotest.run "Apply analysis"
    [
      ( "parse diagnostic",
        [
          Alcotest.test_case "two inferred arguments" `Quick
            (test_parse_diagnostic "(lemma A B)" [ a; b ]);
          Alcotest.test_case "inferred and unresolved arguments" `Quick
            (test_parse_diagnostic "(lemma A ?X)" [ a; x ]);
          Alcotest.test_case "two unresolved arguments" `Quick
            (test_parse_diagnostic "(lemma ?X ?Y)" [ x; y ]);
          Alcotest.test_case "arguments split across lines" `Quick
            (test_parse_diagnostic "(lemma A\n B)" [ a; b ]);
          Alcotest.test_case "reject a different lemma" `Quick
            (test_reject_diagnostic "(other A B)");
          Alcotest.test_case "reject a lemma starting with the lemma name"
            `Quick
            (test_reject_diagnostic "(lemma_other A B)");
          Alcotest.test_case "reject a missing closing parenthesis" `Quick
            (test_reject_diagnostic "(lemma A B");
          Alcotest.test_case "reject an empty message" `Quick
            (test_reject_diagnostic "");
        ] );
      ( "fill holes",
        [
          Alcotest.test_case "fill empty implicit holes" `Quick
            test_fill_implicit_holes_both_empty;
          Alcotest.test_case "fill implicit holes with empty bindings" `Quick
            test_fill_implicit_holes_bindings_empty;
          Alcotest.test_case "fill implicit holes binding first" `Quick
            test_fill_implicit_holes_one_to_bind_first;
          Alcotest.test_case "fill implicit holes binding in the middle" `Quick
            test_fill_implicit_holes_one_to_bind_middle;
          Alcotest.test_case "fill implicit holes two bindings" `Quick
            test_fill_implicit_holes_two_bindings;
          Alcotest.test_case "reject a binding when there are no holes" `Quick
            (test_excess_bindings [ a; b ] [ c_constr ]);
          Alcotest.test_case "reject a binding left after filling a hole" `Quick
            (test_excess_bindings [ x ] [ c_constr; d_constr ]);
        ] );
      ( "explicit arguments",
        [
          Alcotest.test_case "explicit arguments of an empty list" `Quick
            test_explicit_arguments_empty;
          Alcotest.test_case "explicit simple arguments" `Quick
            test_explicit_arguments_simple;
          Alcotest.test_case "unresolved first argument" `Quick
            test_explicit_arguments_unresolved_first;
          Alcotest.test_case "unresolved last argument" `Quick
            test_explicit_arguments_unresolved_last;
          Alcotest.test_case "unresolved middle argument" `Quick
            test_explicit_arguments_unresolved_middle;
        ] );
    ]
