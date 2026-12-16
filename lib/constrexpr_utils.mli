val constrexpr_to_string : Constrexpr.constr_expr -> string
val constrexpr_of_string : string -> (Constrexpr.constr_expr, Error.t) result
val get_cref_qualid : Constrexpr.constr_expr -> Libnames.qualid option

val get_fun_name_in_constrexpr :
  Constrexpr.constr_expr -> Libnames.qualid option

val get_fun_names_in_constrexpr : Constrexpr.constr_expr -> Libnames.qualid list
val get_func_args : Constrexpr.constr_expr -> Constrexpr.constr_expr list

val decompose_application :
  Constrexpr.constr_expr ->
  (Libnames.qualid * Constrexpr.constr_expr list) option

val make_ref : string -> Constrexpr.constr_expr

val make_imp :
  Constrexpr.constr_expr -> Constrexpr.constr_expr -> Constrexpr.constr_expr

val get_premises : Constrexpr.constr_expr -> Constrexpr.constr_expr list
val get_conclusion : Constrexpr.constr_expr -> Constrexpr.constr_expr option

val map_conclusion :
  (Constrexpr.constr_expr -> Constrexpr.constr_expr) ->
  Constrexpr.constr_expr ->
  Constrexpr.constr_expr

val is_constrexpr_c_app_named : Constrexpr.constr_expr -> string -> bool

val replace_fun_name_in_constrexpr :
  string -> string -> Constrexpr.constr_expr -> Constrexpr.constr_expr

val replace_notation_in_constrexpr :
  string -> string -> Constrexpr.constr_expr -> Constrexpr.constr_expr
