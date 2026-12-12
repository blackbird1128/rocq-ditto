type constructive_tactic_kind =
  | Inner_pasch_full
  | Inner_pasch_partial
  | Segment_construction
  | Eq_Dec_Points
  | DestructC_with_args
  | DestructC_no_args
  | ElimC_no_args
  | ApplyC
  | EapplyC
  | Nexists
  | AssertNN_named_no_args
  | AssertNN_named_with_args
[@@deriving enum]

val get_alias_kn : constructive_tactic_kind -> Names.KerName.t option

val map_raw_tactic_expr_steps_nodes :
  (Ltac_plugin.Tacexpr.raw_tactic_expr -> Ltac_plugin.Tacexpr.raw_tactic_expr) ->
  Syntax_node.t list ->
  Transforming_step.t list

val map_raw_tactic_expr_steps :
  (Ltac_plugin.Tacexpr.raw_tactic_expr -> Ltac_plugin.Tacexpr.raw_tactic_expr) ->
  Rocq_document.t ->
  Transforming_step.t list

val is_constrexpr_destructC_special_case : Constrexpr.constr_expr -> bool

val make_destructC_specialized :
  ?intro_pattern:
    Constrexpr.constr_expr Tactypes.or_and_intro_pattern_expr CAst.t ->
  Constrexpr.constr_expr ->
  Ltac_plugin.Tacexpr.raw_tactic_expr option

val make_destructC :
  ?intro_pattern:
    Constrexpr.constr_expr Tactypes.or_and_intro_pattern_expr CAst.t ->
  Genarg.raw_generic_argument ->
  Ltac_plugin.Tacexpr.raw_tactic_expr

val make_applyC_specialized :
  bool -> Constrexpr.constr_expr -> Ltac_plugin.Tacexpr.raw_tactic_expr option

val make_applyC :
  bool ->
  Constrexpr.constr_expr list ->
  Ltac_plugin.Tacexpr.raw_tactic_expr option

val is_introsC :
  Names.KerName.t ->
  Ltac_plugin.Tacexpr.r_dispatch Ltac_plugin.Tacexpr.gen_tactic_arg list ->
  bool

val make_introsC :
  Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t list ->
  Ltac_plugin.Tacexpr.raw_tactic_expr option

val replace_exists_by_nexists :
  Ltac_plugin.Tacexpr.raw_tactic_expr -> Ltac_plugin.Tacexpr.raw_tactic_expr

val attach_node_after_pred :
  Rocq_document.t ->
  Syntax_node.t ->
  ?reverse:bool ->
  (Syntax_node.t -> bool) ->
  (Transforming_step.t list, Error.t) result

val attach_node_after_pred_in_file :
  Rocq_document.t ->
  Syntax_node.t ->
  string ->
  ?reverse:bool ->
  (Syntax_node.t -> bool) ->
  (Transforming_step.t list, Error.t) result

val attach_node_after_requires :
  Rocq_document.t -> Syntax_node.t -> (Transforming_step.t list, Error.t) result

val attach_require_to_file :
  Rocq_document.t ->
  require_text:string ->
  string ->
  (Transforming_step.t list, Error.t) result

val is_intros_then_starts_with_exists : Syntax_node.t -> bool
val get_first_and_next : Syntax_node.t -> (Syntax_node.t * Syntax_node.t) option

val get_first_two_and_rest :
  Syntax_node.t -> (Syntax_node.t * Syntax_node.t * Syntax_node.t) option
