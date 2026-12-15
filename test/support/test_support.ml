open Ditto
open Fleche

let sorted_string_testable =
  Alcotest.testable
    Fmt.Dump.(list string)
    (fun a b -> List.sort String.compare a = List.sort String.compare b)

let testable_nary_tree (pp_a : Format.formatter -> 'a -> unit)
    (equal_a : 'a -> 'a -> bool) : 'a Nary_tree.t Alcotest.testable =
  Alcotest.testable (Nary_tree.pp pp_a) (Nary_tree.equal equal_a)

let proof_status_testable = Alcotest.testable Proof.pp_proof_status ( = )
let point_testable = Alcotest.testable Code_point.pp Code_point.equal
let range_testable = Alcotest.testable Code_range.pp ( = )
let uuidm_testable = Alcotest.testable Uuidm.pp ( = )
let error_testable = Alcotest.testable Error.pp ( = )
let goal_select_view_testable = Alcotest.testable Goal_select_view.pp ( = )
let reified_goal_testable = Alcotest.testable Reified_goal.pp ( = )
let sexp_testable = Alcotest.testable Sexplib.Sexp.pp_hum Sexplib.Sexp.equal
let yojson_testable = Alcotest.testable Yojson.Safe.pp Yojson.Safe.equal

let dependency_graph_testable =
  Alcotest.slist
    (Alcotest.pair Alcotest.string (Alcotest.list Alcotest.string))
    (fun (key_a, value_a) (key_b, value_b) ->
      let key_comp = String.compare key_a key_b in
      if key_comp = 0 then List.compare String.compare value_a value_b
      else key_comp)

let vernacexpr_testable =
  Alcotest.testable
    (fun (fmt : Format.formatter) (x : Vernacexpr.vernac_expr) ->
      let repr = Ppvernac.pr_vernac_expr x in
      Pp.pp_with fmt repr)
    ( = )

let vernac_control_gen_r_testable =
  Alcotest.testable
    (fun (fmt : Format.formatter)
         (x :
           ( Vernacexpr.control_flag,
             Vernacexpr.synterp_vernac_expr )
           Vernacexpr.vernac_control_gen_r) ->
      let x_wrapped = CAst.make x in
      let x = Ppvernac.pr_vernac x_wrapped in
      Pp.pp_with fmt x)
    ( = )

let synterp_vernac_expr_testable =
  Alcotest.testable
    (fun (fmt : Format.formatter) (x : Vernacexpr.synterp_vernac_expr) ->
      let s = Serlib.Ser_vernacexpr.sexp_of_synterp_vernac_expr x in
      Sexplib.Sexp.pp_mach fmt s)
    ( = )

let raw_tactic_expr_testable = Alcotest.testable Ltac.pp_raw_tactic ( = )

let expect_ok ~(context : string) ~(pp_error : 'e Fmt.t) : ('a, 'e) result -> 'a
    = function
  | Ok value -> value
  | Error err ->
      Alcotest.failf "%s: expected Ok, got Error: %a" context pp_error err

let expect_some ~(context : string) : 'a option -> 'a = function
  | Some value -> value
  | None -> Alcotest.failf "%s: expected Some, got None" context

let expect_single ~(context : string) ~(pp : 'a Fmt.t) : 'a list -> 'a =
  function
  | [ value ] -> value
  | values ->
      Alcotest.failf "%s: expected exactly one element, got %d: %a" context
        (List.length values)
        Fmt.(Dump.list pp)
        values

let expect_nth ~(context : string) ~(pp : 'a Fmt.t) (index : int)
    (values : 'a list) : 'a =
  match List.nth_opt values index with
  | Some value -> value
  | None ->
      Alcotest.failf
        "%s: expected an element at index %d, but list length is %d: %a" context
        index (List.length values)
        Fmt.(Dump.list pp)
        values

let expect_result_ok ?(context = "Expected Ok") (result : ('a, Error.t) result)
    =
  expect_ok ~context ~pp_error:Error.pp result

let expect_head ~(context : string) (values : 'a list) : 'a =
  match values with
  | value :: _ -> value
  | [] -> Alcotest.failf "%s: expected a non-empty list" context

let expect_nth_default (index : int) (values : 'a list) : 'a =
  expect_nth ~context:"Expected an element at the requested index"
    ~pp:(fun fmt _ -> Format.pp_print_string fmt "<value>")
    index values

let expect_error ~(context : string) : ('a, 'e) result -> 'e = function
  | Error err -> err
  | Ok _ -> Alcotest.failf "%s: expected Error, got Ok" context

let check_list_unique ~(eq : 'a -> 'a -> bool) ~(pp : 'a Fmt.t) (lst : 'a list)
    : unit =
  let rec find_duplicate idx = function
    | [] -> None
    | x :: rest -> (
        let rec find_in_rest duplicate_idx = function
          | [] -> None
          | y :: ys ->
              if eq x y then Some (idx, duplicate_idx, x)
              else find_in_rest (duplicate_idx + 1) ys
        in
        match find_in_rest (idx + 1) rest with
        | Some _ as duplicate -> duplicate
        | None -> find_duplicate (idx + 1) rest)
  in
  match find_duplicate 0 lst with
  | None -> ()
  | Some (first_idx, duplicate_idx, value) ->
      let pp_list = Fmt.Dump.list pp in
      let list_str = Format.asprintf "@[<v>Full list:@ %a@]" pp_list lst in
      Alcotest.failf
        "List contains duplicate elements at indices %d and %d: %a\n%s"
        first_idx duplicate_idx pp value list_str

let check_list_sorted ~(cmp : 'a -> 'a -> int) ~(pp : 'a Fmt.t) (lst : 'a list)
    : unit =
  let rec find_failure idx = function
    | [] | [ _ ] -> None
    | x :: y :: rest ->
        if cmp x y <= 0 then find_failure (idx + 1) (y :: rest)
        else Some (idx, x, y)
  in
  match find_failure 0 lst with
  | None -> ()
  | Some (idx, x, y) ->
      let pp_list = Fmt.Dump.list pp in
      let list_str = Format.asprintf "@[<v>Full list:@ %a@]" pp_list lst in
      Alcotest.failf "List is not sorted at index %d: %a > %a\n%s" idx pp x pp y
        list_str

let document_to_range_representation_pairs (doc : Rocq_document.t) :
    (string * Code_range.t) list =
  List.map (fun node -> (Syntax_node.repr node, node.range)) doc.elements

let parse_json_target (json : Yojson.Safe.t) : (string * Code_range.t) list =
  let open Yojson.Safe.Util in
  json |> to_list
  |> List.map (fun elem ->
      let range =
        Code_range.of_yojson (member "range" elem)
        |> expect_ok ~context:"Parsing target range" ~pp_error:Fmt.string
      in
      let repr = to_string (member "repr" elem) in
      (repr, range))

let get_target (uri_str : string) : (string * Code_range.t) list =
  let uri_str_without_ext = Filename.remove_extension uri_str in
  let target = uri_str_without_ext ^ "_target.v.target.json" in
  let target_doc = Yojson.Safe.from_file target in
  parse_json_target target_doc

let diagnostic (message : string) : Lang.Diagnostic.t =
  let origin : Lang.Point.t = { line = 0; character = 0; offset = 0 } in
  {
    range = { start = origin; end_ = origin };
    severity = Lang.Diagnostic.Severity.information;
    message = Pp.str message;
    data = None;
  }

let raw_tacexpr (repr : string) : Ltac_plugin.Tacexpr.raw_tactic_expr =
  Syntax_node.string_to_raw_tactic_expr repr
  |> expect_result_ok
       ~context:(Printf.sprintf "Create a raw tacexpr from %s" repr)

let point ~(line : int) ~(char : int) : Code_point.t =
  Code_point.make ~line ~character:char
  |> expect_result_ok ~context:"creating a point for testing"

let range ~(start : Code_point.t) ~(end_ : Code_point.t) : Code_range.t =
  Code_range.make start end_
  |> expect_result_ok ~context:"creating a range for testing"

let node ?(start = Code_point.dummy) (repr : string) : Syntax_node.t =
  Syntax_node.syntax_node_of_string repr start
  |> expect_result_ok ~context:(Printf.sprintf "Creating a node from %s" repr)

let comment_node_at (start_line : int) (start_char : int) (repr : string) :
    Syntax_node.t =
  let start_point : Code_point.t = point ~line:start_line ~char:start_char in

  Syntax_node.comment_of_string repr start_point
  |> expect_result_ok ~context:"Error creating a dummy node from representation"

let comment_node ?(start = Code_point.dummy) (repr : string) : Syntax_node.t =
  Syntax_node.comment_of_string repr start
  |> expect_result_ok ~context:(Printf.sprintf "Creating a node from %s" repr)

let parse_document (doc : Doc.t) : Rocq_document.t =
  Rocq_document.parse_document doc |> expect_result_ok

let get_proofs (doc : Doc.t) : Proof.t list =
  parse_document doc |> Rocq_document.get_proofs |> expect_result_ok

let check_proof_statuses (expected : Proof.proof_status list) (doc : Doc.t) () =
  let actual = get_proofs doc |> List.map Proof.status in
  Alcotest.(check (list proof_status_testable)) "Proof statuses" expected actual

let check_parsing (expected : string list) (doc : Doc.t) () =
  let doc = parse_document doc in
  let actual = List.map Syntax_node.repr doc.elements in
  Alcotest.(check (list string)) "Parsed nodes" expected actual

let check_transformation
    (transform : Rocq_document.t -> (Rocq_document.t, Error.t) result)
    (doc : Doc.t) () =
  let uri = Lang.LUri.File.to_string_uri doc.uri in
  let parsed = parse_document doc in
  let expected = get_target uri in
  let actual =
    transform parsed |> expect_result_ok
    |> document_to_range_representation_pairs
  in
  Alcotest.(check (list (pair string range_testable)))
    "Transformed document" expected actual

let test_proof_transformation
    (proof_transformation :
      Rocq_document.t -> Proof.t -> (Transforming_step.t list, Error.t) result)
    (doc : Doc.t) () : unit =
  let uri_str = Lang.LUri.File.to_string_uri doc.uri in
  let doc = Rocq_document.parse_document doc |> expect_result_ok in

  let parsed_target = get_target uri_str in

  let new_doc =
    Transformations.apply_proof_transformation proof_transformation doc
  in

  let new_doc_res = Result.map document_to_range_representation_pairs new_doc in
  Alcotest.(check (result (list (pair string range_testable)) error_testable))
    "The two list should be the same " (Ok parsed_target) new_doc_res

let test_doc_transformation
    (doc_transformation :
      Rocq_document.t -> (Transforming_step.t list, Error.t) result)
    (doc : Doc.t) () : unit =
  let uri_str = Lang.LUri.File.to_string_uri doc.uri in
  let doc = Rocq_document.parse_document doc |> expect_result_ok in

  let parsed_target = get_target uri_str in

  let new_doc =
    Transformations.apply_doc_transformation doc_transformation doc
  in

  let new_doc_res = Result.map document_to_range_representation_pairs new_doc in

  Alcotest.(check (result (list (pair string range_testable)) error_testable))
    "The two list should be the same" (Ok parsed_target) new_doc_res

let remove_node_test ~(remove_method : Rocq_document.remove_method)
    (index : int) =
  check_transformation (fun doc ->
      let node = expect_nth_default index doc.elements in
      Rocq_document.remove_node_with_id ~remove_method node.id doc)

let add_node_test ~(shift_method : Rocq_document.shift_method)
    (node : Syntax_node.t) =
  check_transformation (fun doc ->
      Rocq_document.insert_node node ~shift_method doc)

let replace_node_test (index_replaced : int) (new_node : Syntax_node.t) =
  check_transformation (fun doc ->
      let node = expect_nth_default index_replaced doc.elements in
      Rocq_document.replace_node node.id new_node doc)

let sexp_of_syntax_node (x : Syntax_node.t) : Sexplib.Sexp.t =
  let open Sexplib in
  Sexp.(Atom (Syntax_node.repr x))

let sexp_of_proof_tree (x : Syntax_node.t Nary_tree.t) : Sexplib.Sexp.t =
  Nary_tree.sexp_of sexp_of_syntax_node x

let rec simplify (sexp : Sexplib.Sexp.t) : Sexplib.Sexp.t =
  let open Sexplib.Sexp in
  match sexp with
  | List [ x ] -> simplify x
  | List xs -> List (List.map simplify xs)
  | Atom _ as a -> a

let print_tree ?(prefix = "") (sexp : Sexplib.Sexp.t) : unit =
  let open Sexplib.Sexp in
  let rec aux prefix sexp =
    match sexp with
    | Atom s -> Printf.printf "%s%s\n" prefix s
    | List lst ->
        let len = List.length lst in
        List.iteri
          (fun i x ->
            let is_last = i = len - 1 in
            let branch = if is_last then "└── " else "├── " in
            let next_prefix =
              if is_last then prefix ^ "    " else prefix ^ "│   "
            in
            match x with
            | Atom s -> Printf.printf "%s%s%s\n" prefix branch s
            | List _ ->
                Printf.printf "%s%s()\n" prefix branch;
                aux next_prefix x)
          lst
  in
  aux prefix (simplify sexp)

let point_of_pair (line, char) = point ~line ~char

let ordered_range (a : Code_point.t) (b : Code_point.t) : Code_range.t =
  let start, end_ = if Code_point.compare a b <= 0 then (a, b) else (b, a) in
  range ~start ~end_

let point_in_range_arbitrary ?(line_start : int = 0) ~(line_end : int)
    ?(char_start : int = 0) ~(char_end : int) () : Code_point.t QCheck.arbitrary
    =
  QCheck.map
    ~rev:(fun (p : Code_point.t) -> (p.line, p.character))
    point_of_pair
    (QCheck.pair
       (QCheck.int_range line_start line_end)
       (QCheck.int_range char_start char_end))

let point_arbitrary : Code_point.t QCheck.arbitrary =
  QCheck.map
    ~rev:(fun (p : Code_point.t) -> (p.line, p.character))
    point_of_pair
    (QCheck.pair QCheck.int_pos QCheck.int_pos)

let text_with_newlines_arbitrary : string QCheck.arbitrary =
  QCheck.string_of
    QCheck.Gen.(oneof_weighted [ (9, char_printable); (1, return '\n') ])

let single_line_text_arbitrary : string QCheck.arbitrary =
  QCheck.string_of
    QCheck.Gen.(
      oneof [ char_range '0' '9'; char_range 'a' 'z'; char_range 'A' 'Z' ])

let comment_node_arbitrary : Syntax_node.t QCheck.arbitrary =
  QCheck.map
    ~rev:(fun (node : Syntax_node.t) ->
      let repr = Syntax_node.repr node in
      let body = String.sub repr 2 (String.length repr - 4) in
      (node.range.start, body))
    (fun (start, body) ->
      Syntax_node.comment_of_string ("(*" ^ body ^ "*)") start
      |> expect_result_ok ~context:"creating an arbitrary comment node")
    (QCheck.pair point_arbitrary text_with_newlines_arbitrary)

let range_arbitrary ?(point : Code_point.t QCheck.arbitrary = point_arbitrary)
    () : Code_range.t QCheck.arbitrary =
  QCheck.map
    ~rev:(fun (r : Code_range.t) -> (r.start, r.end_))
    (fun (a, b) -> ordered_range a b)
    (QCheck.pair point point)

let empty_range_arbitrary : Code_range.t QCheck.arbitrary =
  QCheck.map
    ~rev:(fun (r : Code_range.t) -> r.start)
    (fun (p : Code_point.t) -> range ~start:p ~end_:p)
    point_arbitrary
