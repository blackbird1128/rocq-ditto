open Ditto
open Fleche

val sorted_string_testable : string list Alcotest.testable
val proof_status_testable : Proof.proof_status Alcotest.testable
val point_testable : Code_point.t Alcotest.testable
val range_testable : Code_range.t Alcotest.testable
val uuidm_testable : Uuidm.t Alcotest.testable
val error_testable : Error.t Alcotest.testable
val goal_select_view_testable : Goal_select_view.t Alcotest.testable
val reified_goal_testable : string Coq.Goals.Reified_goal.t Alcotest.testable
val dependency_graph_testable : (string * string list) list Alcotest.testable
val vernacexpr_testable : Vernacexpr.vernac_expr Alcotest.testable
val sexp_testable : Sexplib.Sexp.t Alcotest.testable
val yojson_testable : Yojson.Safe.t Alcotest.testable

val vernac_control_gen_r_testable :
  ( Vernacexpr.control_flag,
    Vernacexpr.synterp_vernac_expr )
  Vernacexpr.vernac_control_gen_r
  Alcotest.testable

val synterp_vernac_expr_testable :
  Vernacexpr.synterp_vernac_expr Alcotest.testable

val raw_tactic_expr_testable :
  Ltac_plugin.Tacexpr.raw_tactic_expr Alcotest.testable

val testable_nary_tree :
  (Format.formatter -> 'a -> unit) ->
  ('a -> 'a -> bool) ->
  'a Nary_tree.t Alcotest.testable

val expect_ok : context:string -> pp_error:'e Fmt.t -> ('a, 'e) result -> 'a
val expect_some : context:string -> 'a option -> 'a
val expect_single : context:string -> pp:'a Fmt.t -> 'a list -> 'a
val expect_nth : context:string -> pp:'a Fmt.t -> int -> 'a list -> 'a
val expect_head : context:string -> 'a list -> 'a
val expect_error : context:string -> ('a, 'e) result -> 'e
val expect_nth_default : int -> 'a list -> 'a
val expect_result_ok : ?context:string -> ('a, Error.t) result -> 'a
val check_list_unique : eq:('a -> 'a -> bool) -> pp:'a Fmt.t -> 'a list -> unit
val check_list_sorted : cmp:('a -> 'a -> int) -> pp:'a Fmt.t -> 'a list -> unit

val document_to_range_representation_pairs :
  Rocq_document.t -> (string * Code_range.t) list

val get_target : string -> (string * Code_range.t) list
val diagnostic : string -> Lang.Diagnostic.t
val raw_tacexpr : string -> Ltac_plugin.Tacexpr.raw_tactic_expr
val point : line:int -> char:int -> Code_point.t
val range : start:Code_point.t -> end_:Code_point.t -> Code_range.t
val node : ?start:Code_point.t -> string -> Syntax_node.t
val comment_node_at : int -> int -> string -> Syntax_node.t
val comment_node : ?start:Code_point.t -> string -> Syntax_node.t
val parse_document : Doc.t -> Rocq_document.t
val get_proofs : Doc.t -> Proof.t list
val check_proof_statuses : Proof.proof_status list -> Doc.t -> unit -> unit
val check_parsing : string list -> Doc.t -> unit -> unit

val check_transformation :
  (Rocq_document.t -> (Rocq_document.t, Error.t) result) ->
  Doc.t ->
  unit ->
  unit

val test_proof_transformation :
  (Rocq_document.t -> Proof.t -> (Transforming_step.t list, Error.t) result) ->
  Doc.t ->
  unit ->
  unit

val test_doc_transformation :
  (Rocq_document.t -> (Transforming_step.t list, Error.t) result) ->
  Doc.t ->
  unit ->
  unit

val remove_node_test :
  remove_method:Rocq_document.remove_method -> int -> Doc.t -> unit -> unit

val add_node_test :
  shift_method:Rocq_document.shift_method ->
  Syntax_node.t ->
  Doc.t ->
  unit ->
  unit

val replace_node_test : int -> Syntax_node.t -> Doc.t -> unit -> unit
val sexp_of_syntax_node : Syntax_node.t -> Sexplib.Sexp.t
val sexp_of_proof_tree : Syntax_node.t Nary_tree.t -> Sexplib.Sexp.t
val simplify : Sexplib.Sexp.t -> Sexplib.Sexp.t
val print_tree : ?prefix:string -> Sexplib.Sexp.t -> unit

val point_in_range_arbitrary :
  ?line_start:int ->
  line_end:int ->
  ?char_start:int ->
  char_end:int ->
  unit ->
  Code_point.t QCheck.arbitrary

val point_arbitrary : Code_point.t QCheck.arbitrary
val text_with_newlines_arbitrary : string QCheck.arbitrary
val single_line_text_arbitrary : string QCheck.arbitrary
val comment_node_arbitrary : Syntax_node.t QCheck.arbitrary

val range_arbitrary :
  ?point:Code_point.t QCheck.arbitrary -> unit -> Code_range.t QCheck.arbitrary

val empty_range_arbitrary : Code_range.t QCheck.arbitrary
