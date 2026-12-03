val intro_pattern_of_varname :
  string -> Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t

val pair_intro_pattern :
  Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t ->
  Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t ->
  Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t

val intro_pattern_to_or_and_intro_pattern :
  Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t ->
  Constrexpr.constr_expr Tactypes.or_and_intro_pattern_expr CAst.t option

val split_intro_pattern :
  Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t ->
  (Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t
  * Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t)
  option
