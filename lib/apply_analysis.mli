open Ltac_plugin

type application_argument =
  | Inferred of string
  | Supplied of Constrexpr.constr_expr
  | Unresolved of string

type application = {
  lemma : Libnames.qualid;
  arguments : application_argument list;
}

type binding = Constrexpr.constr_expr Tacexpr.with_bindings_arg

val pp_application_argument : Format.formatter -> application_argument -> unit
val application_argument_to_string : application_argument -> string

val parse_diagnostic_into_apply_args :
  string -> Lang.Diagnostic.t -> (application_argument list, Error.t) result

val fill_implicit_holes :
  application_argument list ->
  Constrexpr.constr_expr list ->
  (application_argument list, Error.t) result

val fill_args :
  application_argument list ->
  Constrexpr.constr_expr Tactypes.bindings ->
  (application_argument list, Error.t) result

val make_argument :
  string ->
  ( Constrexpr.constr_expr * Constrexpr.explicitation CAst.t option,
    Error.t )
  result

val explicit_arguments :
  application_argument list ->
  ( (Constrexpr.constr_expr * Constrexpr.explicitation CAst.t option) list,
    Error.t )
  result

val supplied_arguments :
  application_argument list ->
  ( (Constrexpr.constr_expr * Constrexpr.explicitation CAst.t option) list,
    Error.t )
  result

val make_apply_constrexpr :
  Libnames.qualid ->
  (Constrexpr.constr_expr * Constrexpr.explicitation CAst.t option) list ->
  Constrexpr.constr_expr

val analyse_apply_binding :
  run_probe:
    (Tacexpr.raw_tactic_expr -> (Lang.Diagnostic.t list, Error.t) result) ->
  eflag:bool ->
  previous_bindings:binding list ->
  binding ->
  (application list, Error.t) result
