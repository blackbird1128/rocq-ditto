open Ltac_plugin

val tacexpr_map_with_constr :
  (Tacexpr.raw_tactic_expr -> Tacexpr.raw_tactic_expr) ->
  (Constrexpr.constr_expr -> Constrexpr.constr_expr) ->
  Tacexpr.raw_tactic_expr ->
  Tacexpr.raw_tactic_expr

val tacexpr_map_with_constr_result :
  (Tacexpr.raw_tactic_expr -> (Tacexpr.raw_tactic_expr, 'e) result) ->
  (Constrexpr.constr_expr -> Constrexpr.constr_expr) ->
  Tacexpr.raw_tactic_expr ->
  (Tacexpr.raw_tactic_expr, 'e) result

val tacexpr_map :
  (Tacexpr.raw_tactic_expr -> Tacexpr.raw_tactic_expr) ->
  Tacexpr.raw_tactic_expr ->
  Tacexpr.raw_tactic_expr

val tacexpr_map_result :
  (Tacexpr.raw_tactic_expr -> (Tacexpr.raw_tactic_expr, 'e) result) ->
  Tacexpr.raw_tactic_expr ->
  (Tacexpr.raw_tactic_expr, 'e) result

val tacexpr_fold :
  ('acc -> Tacexpr.raw_tactic_expr -> 'acc) ->
  'acc ->
  Tacexpr.raw_tactic_expr ->
  'acc

val is_idtac : Tacexpr.raw_tactic_expr -> bool
val simplify : Tacexpr.raw_tactic_expr -> Tacexpr.raw_tactic_expr
val is_transparent_for_schedule : Tacexpr.raw_tactic_expr -> bool

val prefix_before :
  eq:(Tacexpr.raw_tactic_expr -> Tacexpr.raw_tactic_expr -> bool) ->
  target:Tacexpr.raw_tactic_expr ->
  Tacexpr.raw_tactic_expr ->
  Tacexpr.raw_tactic_expr option

val prefix_including :
  eq:(Tacexpr.raw_tactic_expr -> Tacexpr.raw_tactic_expr -> bool) ->
  target:Tacexpr.raw_tactic_expr ->
  Tacexpr.raw_tactic_expr ->
  Tacexpr.raw_tactic_expr option

val prefix_inject :
  eq:(Tacexpr.raw_tactic_expr -> Tacexpr.raw_tactic_expr -> bool) ->
  target:Tacexpr.raw_tactic_expr ->
  injected:Tacexpr.raw_tactic_expr ->
  Tacexpr.raw_tactic_expr ->
  Tacexpr.raw_tactic_expr option

val tacexpr_map_with_states :
  Coq.Limits.Token.t ->
  ?selector:Goal_select.t ->
  ?is_candidate:(Tacexpr.raw_tactic_expr -> bool) ->
  Coq.State.t ->
  Tacexpr.raw_tactic_expr ->
  (Coq.State.t ->
  Coq.State.t ->
  Tacexpr.raw_tactic_expr ->
  Tacexpr.raw_tactic_expr) ->
  (Tacexpr.raw_tactic_expr, Error.t) result
(** Map a [raw_tactic_expr] while automatically computing the state before and
    after the current subexpression when calling [f]. [f] is called only for
    subexpressions accepted by [is_candidate], which defaults to accepting every
    subexpression. If either prefix fails to replay, skip [f] for that
    subexpression and continue traversal. *)

val tacexpr_map_with_state_before :
  Coq.Limits.Token.t ->
  ?selector:Goal_select.t ->
  ?is_candidate:(Tacexpr.raw_tactic_expr -> bool) ->
  Coq.State.t ->
  Tacexpr.raw_tactic_expr ->
  (Coq.State.t -> Tacexpr.raw_tactic_expr -> Tacexpr.raw_tactic_expr) ->
  (Tacexpr.raw_tactic_expr, Error.t) result
(** Like [tacexpr_map_with_states], but only replay the prefix before each
    candidate. Skip [f] if that replay fails. *)
