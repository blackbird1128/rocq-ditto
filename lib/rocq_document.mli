open Fleche

type t = private {
  filename : string;
  elements : Syntax_node.t list;
  document_repr : string;
  root_state : Coq.State.t;
      (* the root state is the state before the execution of any node in the document, provided by Fleche during parsing *)
}

type remove_method = LeaveBlank | ShiftNode
type shift_method = ShiftVertically | ShiftHorizontally

val pp : Format.formatter -> t -> unit

val parse_document : Doc.t -> (t, Error.t) result
(** Parse a Fleche document to a Rocq document. [parse_document doc] parses the
    comments of a Rocq document, merge them with the sentences of the document
    and returns [Ok doc] if the comments are correctly parsed *)

val parse_template_string : string -> (Syntax_node.t list, Error.t) result

val parse_template : root_state:Coq.State.t -> string -> (t, Error.t) result
(** Parse a .v document to a Rocq document. [parse_template root_state filename]
    only parse the document, and doesn't execute any node inside. As such, the
    output document may not execute properly in context, even if it parses
    correctly *)

val element_with_id_opt : Uuidm.t -> t -> Syntax_node.t option
(** Find an element with a specific ID in a document.
    [element_with_id_opt element_id doc] returns [Some element] if an element
    with the given [element_id] exists in [doc], otherwise returns [None]. *)

val proof_with_id_opt : Uuidm.t -> t -> (Proof.t option, Error.t) result
(** Find a proof by id. [proof_with_id_opt proof_id doc] returns
    [Ok (Some element)] if a proof has a proposition with the given [proof_id]
    in [doc]. if a proof has a proposition with the given [proof_id] exists in
    [doc], otherwise returns [None]. Return [Ok None] if no such proof is found
    and [Error err] if the document proof parsing fail *)

val proof_with_name_opt : string -> t -> (Proof.t option, Error.t) result
(** Find a proof by name. [proof_with_name_opt proof_name doc] returns
    [Ok (Some element)] if proofs are parsed correctly and a proof has the name
    [proof_name] where [proof_name] match the ident_decl of a command in
    \{Theorem, Lemma, Fact, Remark, Corollary, Proposition, Property\} for
    example. Return [Ok None] if no such proof is found and [Error err] if the
    document proof parsing fail *)

val split_at_id :
  Uuidm.t -> t -> (Syntax_node.t list * Syntax_node.t list, Error.t) result
(** Split a document in two list of nodes, between and after the target id.
    [split_at_id target_id doc] split [doc.elements] into two list, one with the
    elements positioned before [target_id] and one with the elements after
    [target_id]. [target_id] node is excluded, and if not found, return an Error
*)

val sections_of_node : t -> Syntax_node.t -> (Names.Id.t list, Error.t) result
val get_section_nodes : t -> string -> (Syntax_node.t * Syntax_node.t) option

val get_node_section_close :
  t -> Syntax_node.t -> (Syntax_node.t, Error.t) result

val remove_node_with_id :
  Uuidm.t -> ?remove_method:remove_method -> t -> (t, Error.t) result
(** Remove a node with a specific ID from the document.
    [remove_node_with_id ?remove_method target_id doc] removes the element with
    the given [target_id] from the document [doc]. If the element is found, it
    returns a new document with the element removed wrapped in [Ok], potentially
    adjusting the line numbers of subsequent elements. If the [remove_method] is
    [LeaveBlank] then the other nodes are not moved. If the element is not
    found, it returns an [Error] indicating that the element wasn't found. *)

val insert_node :
  Syntax_node.t -> ?shift_method:shift_method -> t -> (t, Error.t) result
(** Insert a new node into the document.
    [insert_node new_node ?shift_method doc] attempt to insert [new_node] into
    the document by shifting the other nodes further to make space. Can fail if
    the [shift_method] is [ShiftHorizontally] and the node inserted has an
    height higher than one or one of the node after on the line has an height
    higher than one. *)

val replace_node : Uuidm.t -> Syntax_node.t -> t -> (t, Error.t) result
(** Replace a node inside the document. [replace_node target_id new_node doc]
    replace the node with id [target_id] by [new_node]. Fail and return [Error]
    if a node with [target_id] isn't found in the document. *)

val get_proofs : t -> (Proof.t list, Error.t) result
(** Extract proofs from a document. [get_proofs doc] takes a document [doc] of
    type [t] and returns a list of proofs. Each proof is a contiguous
    sub-sequence of the document that start at a node making the interpreter
    goes into proof mode and end by a node making the interpreter exit proof
    mode*)

val get_proofs_named : t -> string list -> (Proof.t list, Error.t) result

val get_ltac_outside_proofs : t -> (Syntax_node.t list, Error.t) result
(** Extract Ltac nodes outside of proof blocks*)

val dump_elements_to_string : Syntax_node.t list -> (string, Error.t) result
(** Convert a list of [Syntax_node.t] to a string representation as they would
    be represented *)

val dump_to_string : t -> (string, Error.t) result
(** Convert an annotated document to a string representation.
    [dump_to_string doc] returns a string wrapped in [Ok] that represents the
    structure of the annotated document [doc], formatting the nodes according to
    their positions and characters in the document. If the document is
    malformed, return [Error] *)

val apply_transformation_step : Transforming_step.t -> t -> (t, Error.t) result
(** Apply a transformation step to a document.
    [apply_transformation_step step doc] returns a [Rocq_document] wrapped in
    with the following function applied:
    - [Remove id]: [remove_node_with_id id ShiftNode doc]
    - [Replace id new_node]: [replace_node id new_node doc]
    - [Add new_node]: [insert_node new_node doc]
    - [Attach attached_node attach_position anchor_id] : Use an heuristic to
      place a node either a [LineBefore] or a [LineAfter] the node with id
      [anchor_id], fail with error if the anchor isn't found. *)

val apply_transformations_steps :
  Transforming_step.t list -> t -> (t, Error.t) result
(** Repeatably apply [apply_transformation_step].
    [apply_transformation_steps steps doc] fold [doc] until one step return an
    [Error] or the resulting document is returned wrapped in [Ok] *)
