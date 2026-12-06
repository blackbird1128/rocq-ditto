type proof_status = Admitted | Proved | Aborted
[@@deriving show { with_path = false }]

val pp_proof_status : Format.formatter -> proof_status -> unit

type closing = private { node : Syntax_node.t; status : proof_status }

type t = private {
  opening : Syntax_node.t;
  proof_steps : Syntax_node.t list;
  closing : closing;
}
(** Represents a proof in a Coq document. [proof] contains the initial
    proposition and a list of proof steps. *)

val make :
  opening:Syntax_node.t ->
  body:Syntax_node.t list ->
  closing_node:Syntax_node.t ->
  (t, Error.t) result

val equal : t -> t -> bool

val get_theorem_kind : t -> Decls.theorem_kind option
(** Get the theorem kind of a proof. If the proof isn't a basic assertion
    command ie: Theorem, Lemma, Fact, Remark, Property, Proposition or
    Corollary, return [None], otherwise return the kind of the theorem. *)

val get_constr_expr : t -> Constrexpr.constr_expr option
(** Get the constr_expr of the proof. If the proof start a theorem or a proof
    (as it should) return the [Constrexpr.constr_expr] representing the
    expression stated by the proof or theorem, otherwise return [None] *)

type theorem_components = {
  kind : Decls.theorem_kind;
  name : Names.lident;
  universe : Constrexpr.universe_decl_expr option;
  binders : Constrexpr.local_binder_expr list;
  expr : Constrexpr.constr_expr;
}

val get_theorem_components : t -> theorem_components option

val syntax_node_of_theorem_components :
  theorem_components -> Code_point.t -> Syntax_node.t

val syntax_node_of_theorem_components_in_state :
  token:Coq.Limits.Token.t ->
  st:Coq.State.t ->
  theorem_components ->
  Code_point.t ->
  (Syntax_node.t, Error.t) result

val get_proof_name : t -> Names.Id.t option
(** Retrieve the name of the proof's proposition if available.
    [get_proof_name p] returns [Some name] if the proof [p] has a proposition
    with a name, otherwise it returns [None]. *)

val is_proof_named : Names.Id.t -> t -> bool

val status : t -> proof_status
(** Get the proof status of a proof. [status proof] returns a [proof_status]
    matching the status of the last node of the proof. Returns [Aborted] for
    both [Abort] and [Abort All]. *)

val get_proof_conclusion : t -> Constrexpr.constr_expr option

val map_proof_proposition :
  (Constrexpr.constr_expr -> Constrexpr.constr_expr) ->
  t ->
  Transforming_step.t option

val map_proof_proposition_in_state :
  (Constrexpr.constr_expr -> Constrexpr.constr_expr) ->
  token:Coq.Limits.Token.t ->
  st:Coq.State.t ->
  t ->
  (Transforming_step.t option, Error.t) result

val map_proof_conclusion :
  (Constrexpr.constr_expr -> Constrexpr.constr_expr) ->
  t ->
  Transforming_step.t option

val all_nodes : t -> Syntax_node.t list
(** Extracts all the nodes from a proof. [all_nodes p] returns a list containing
    the opening of the proof [p], followed by its proof steps, followed by its
    closing node *)

val opening_and_body : t -> Syntax_node.t list
(** Extracts the opening and proof steps from a proof. [opening_and_body p]
    returns a list containing the proposition of the proof [p] followed by its
    proof steps. *)

val body_and_closing : t -> Syntax_node.t list

val of_nodes : Syntax_node.t list -> (t, Error.t) result
(** Create a proof from a list of annotated AST nodes. [of_nodes nodes] takes a
    list of nodes and returns a proof where the first node in the list is used
    as the proposition, and the remaining nodes are the proof steps. If the list
    made of less than two nodes, the first node can't open a proof or the last
    node isn't a valid proof end, return an error. *)

val remove : t -> Transforming_step.t list
