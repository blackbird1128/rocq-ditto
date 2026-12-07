open Ltac_plugin

val raw_tactic_expr_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Tacexpr.raw_tactic_expr option

val raw_generic_argument_of_raw_tactic_expr :
  Tacexpr.raw_tactic_expr -> Genarg.raw_generic_argument

val tacdef_bodies_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Tacexpr.tacdef_body list option

val raw_generic_argument_of_tacdef_bodies :
  Tacexpr.tacdef_body list -> Genarg.raw_generic_argument

val constr_expr_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Constrexpr.constr_expr option

val constr_expr_list_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Constrexpr.constr_expr list option

val intro_pattern_list_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Tacexpr.intro_pattern list option

val intro_pattern_of_raw_generic_argument :
  Genarg.raw_generic_argument ->
  Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t option

val open_constr_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Constrexpr.constr_expr option

val raw_generic_argument_of_open_constr :
  Constrexpr.constr_expr -> Genarg.raw_generic_argument

val raw_generic_argument_of_intro_pattern :
  Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t ->
  Genarg.raw_generic_argument

val raw_generic_argument_of_or_and_intro_pattern :
  Constrexpr.constr_expr Tactypes.or_and_intro_pattern_expr CAst.t ->
  Genarg.raw_generic_argument

val raw_generic_argument_of_lident :
  Names.lident -> Genarg.raw_generic_argument

val destruction_arg_of_raw_generic_argument :
  Genarg.raw_generic_argument ->
  (Constrexpr.constr_expr * 'a Tactypes.bindings)
  Serlib.Ser_tactics.destruction_arg
  option

val clause_expr_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Tacexpr.t_nam CAst.t Locus.clause_expr option

val bindings_list_of_raw_generic_argument :
  Genarg.raw_generic_argument ->
  Constrexpr.constr_expr Tactypes.bindings list option

val raw_generic_argument_of_bindings_list :
  Constrexpr.constr_expr Tactypes.bindings list -> Genarg.raw_generic_argument

val id_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Tacexpr.t_nam option

val raw_generic_argument_of_id : Tacexpr.t_nam -> Genarg.raw_generic_argument

val hyp_list_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Tacexpr.t_nam CAst.t list option

val hyp_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Tacexpr.t_nam CAst.t option

val nat_or_var_of_raw_generic_argument :
  Genarg.raw_generic_argument -> int Locus.or_var list option

val auto_using_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Constrexpr.constr_expr list option

val ltac_use_default_of_raw_generic_argument :
  Genarg.raw_generic_argument -> bool option

val raw_generic_argument_of_ltac_use_default :
  bool -> Genarg.raw_generic_argument

val ltac_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Tacexpr.raw_tactic_expr option

val hintbases_of_raw_generic_argument :
  Genarg.raw_generic_argument -> string list option

val string_of_raw_generic_argument :
  Genarg.raw_generic_argument -> string option

val ref_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Libnames.qualid option

val ref_list_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Libnames.qualid list option

val opt_string_of_raw_generic_argument :
  Genarg.raw_generic_argument -> string option option

val by_arg_tac_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Tacexpr.raw_tactic_expr list option

val clause_dft_concl_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Tacexpr.t_nam CAst.t Locus.clause_expr option

val constr_with_bindings_of_raw_generic_argument :
  Genarg.raw_generic_argument ->
  Constrexpr.constr_expr Serlib.Ser_tactypes.with_bindings option

val rename_idents_of_raw_generic_argument :
  Genarg.raw_generic_argument -> (Tacexpr.t_nam * Tacexpr.t_nam) list option

val ltac_production_item_of_raw_generic_argument :
  Genarg.raw_generic_argument ->
  unit Pptactic.grammar_tactic_prod_item_expr list option

val ltac_tactic_level_of_raw_generic_argument :
  Genarg.raw_generic_argument -> int option option

val test_lpar_id_colon_of_raw_generic_argument :
  Genarg.raw_generic_argument -> unit option

val uconstr_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Constrexpr.constr_expr option

val raw_generic_argument_of_uconstr :
  Constrexpr.constr_expr -> Genarg.raw_generic_argument

val lconstr_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Constrexpr.constr_expr option

val raw_generic_argument_of_lconstr :
  Constrexpr.constr_expr -> Genarg.raw_generic_argument

val ltac_selector_of_raw_generic_argument :
  Genarg.raw_generic_argument -> Goal_select_view.t option option

val raw_generic_argument_of_ltac_selector :
  Goal_select_view.t option -> Genarg.raw_generic_argument

type ltac_command = {
  selector : Goal_select_view.t option;
  info_level : int option;
  raw_tactic_expr : Ltac_plugin.Tacexpr.raw_tactic_expr;
  use_default : bool; (* TODO parse last args *)
}

val raw_arguments_to_goal_selector :
  Genarg.raw_generic_argument list -> Goal_select_view.t option

val raw_generic_argument_to_ltac_info :
  Genarg.raw_generic_argument -> int option

val raw_generic_argument_of_ltac_info : int -> Genarg.raw_generic_argument

val raw_arguments_to_ltac_command :
  Genarg.raw_generic_argument list -> ltac_command option

val ltac_command_to_raw_generic_arguments :
  ltac_command -> Genarg.raw_generic_argument list

val raw_arguments_to_raw_tactic_expr :
  Genarg.raw_generic_argument list -> Ltac_plugin.Tacexpr.raw_tactic_expr option

val raw_arguments_to_tacdef_bodies :
  Genarg.raw_generic_argument list ->
  Ltac_plugin.Tacexpr.tacdef_body list option

val raw_generic_argument_of_empty_ltac_info :
  unit -> Genarg.raw_generic_argument
