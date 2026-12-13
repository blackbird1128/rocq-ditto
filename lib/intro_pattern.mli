val intro_pattern_of_varname :
  string -> Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t

val string_to_intro_pattern_naming_expr :
  string -> Namegen.intro_pattern_naming_expr option

val string_to_intro_pattern_expr :
  string -> 'constr Tactypes.intro_pattern_expr option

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
