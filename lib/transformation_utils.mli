val attach_before_anchor :
  Uuidm.t -> Syntax_node.t list -> Transforming_step.t list * Uuidm.t

val attach_after_anchor :
  Uuidm.t -> Syntax_node.t list -> Transforming_step.t list * Uuidm.t

val map_raw_tactic_expr_in_node :
  ?recursive:bool ->
  (Ltac_plugin.Tacexpr.raw_tactic_expr -> Ltac_plugin.Tacexpr.raw_tactic_expr) ->
  Syntax_node.t ->
  Transforming_step.t option
(** By default, apply the rewrite bottom-up to every tactic subexpression. With
    [recursive:false], apply it once to the whole tactic expression. *)

val map_definition_body :
  (Constrexpr.constr_expr -> Constrexpr.constr_expr) ->
  Syntax_node.t ->
  Transforming_step.t option

val map_definition_body_in_state :
  (Constrexpr.constr_expr -> Constrexpr.constr_expr) ->
  token:Coq.Limits.Token.t ->
  st:Coq.State.t ->
  Syntax_node.t ->
  (Transforming_step.t option, Error.t) result

val map_tacdef_bodies_in_node :
  (Ltac_plugin.Tacexpr.raw_tactic_expr -> Ltac_plugin.Tacexpr.raw_tactic_expr) ->
  (Constrexpr.constr_expr -> Constrexpr.constr_expr) ->
  Syntax_node.t ->
  Transforming_step.t option

val map_syntax_node :
  (Syntax_node.t -> Syntax_node.t) ->
  Syntax_node.t ->
  Transforming_step.t option

val map_vernacexpr_in_node :
  (Vernacexpr.vernac_expr -> Vernacexpr.vernac_expr) ->
  Syntax_node.t ->
  Transforming_step.t option

val map_vernacexpr_in_node_in_state :
  (Vernacexpr.vernac_expr -> Vernacexpr.vernac_expr) ->
  token:Coq.Limits.Token.t ->
  st:Coq.State.t ->
  Syntax_node.t ->
  (Transforming_step.t option, Error.t) result
