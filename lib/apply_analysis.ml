open Ltac_plugin

let ( let* ) = Result.bind

(** Inferred contains the variable name, Supplied contains the value, hole
    contains the name of the variable*)
type application_argument =
  | Inferred of string
  | Supplied of string
  | Unresolved of string

let pp_application_argument (fmt : Format.formatter) (x : application_argument)
    : unit =
  match x with
  | Inferred varname -> Format.fprintf fmt "Inferred (%S)" varname
  | Supplied varvalue -> Format.fprintf fmt "Supplied (%S)" varvalue
  | Unresolved varname -> Format.fprintf fmt "Unresolved (%S)" varname

let application_argument_to_string (x : application_argument) : string =
  Format.asprintf "%a" pp_application_argument x

type application = {
  lemma : Libnames.qualid;
  arguments : application_argument list;
}

type binding = Constrexpr.constr_expr Tacexpr.with_bindings_arg

let parse_argument (arg : string) : application_argument =
  match String_utils.split_prefix ~prefix:"?" arg with
  | Some (_, var_name) -> Unresolved var_name
  | None -> Inferred arg

let parse_diagnostic_into_apply_args (lemma_name : string)
    (diags : Lang.Diagnostic.t list) : application_argument list option =
  match diags with
  | [ diag ] ->
      let tactic_diagnostic_repr = Pp.string_of_ppcmds diag.message in
      if
        String.starts_with ~prefix:"(" tactic_diagnostic_repr
        && String.ends_with ~suffix:")" tactic_diagnostic_repr
      then
        let contents =
          String_utils.remove_prefix ~prefix:"(" tactic_diagnostic_repr
          |> String_utils.remove_suffix ~suffix:")"
        in

        match String_utils.split_words contents with
        | name :: args when String.equal name lemma_name ->
            Some (List.map parse_argument args)
        | _ -> None
      else None
  | _ -> None

let build_ltac_node (apply_prefix : string) (lemma_name : string) :
    (Syntax_node.t, Error.t) result =
  let ltac =
    Printf.sprintf
      "%s;[..| lazymatch goal with\n\
      \ | |- ?G =>\n\
      \     let rec go t :=\n\
      \       first  [ let _ := constr:(t : G) in idtac t\n\
      \              | let t' := open_constr:(t _) in go t'] in\n\
      \     go %s\n\
       end]."
      apply_prefix lemma_name
  in
  Syntax_node.syntax_node_of_string ltac Code_point.dummy

let rec fill_implicit_holes (args : application_argument list)
    (implicit : Constrexpr.constr_expr list) : application_argument list =
  match args with
  | [] -> []
  | x :: tail_args -> (
      match x with
      | Inferred _ -> x :: fill_implicit_holes tail_args implicit
      | Unresolved _ -> (
          match implicit with
          | [] -> x :: fill_implicit_holes tail_args implicit
          | imp :: tail_imp ->
              Supplied (Constrexpr_utils.constrexpr_to_string imp)
              :: fill_implicit_holes tail_args tail_imp)
      | Supplied _ -> x :: fill_implicit_holes tail_args implicit)

let fill_args (args : application_argument list)
    (bindings : Constrexpr.constr_expr Tactypes.bindings) :
    application_argument list =
  match bindings with
  | NoBindings -> args
  | ImplicitBindings implicit_binds -> fill_implicit_holes args implicit_binds
  | ExplicitBindings _ -> args

let[@tail_mod_cons] rec filled_prefix (args : application_argument list) :
    string list =
  match args with
  | Inferred value :: tail | Supplied value :: tail ->
      value :: filled_prefix tail
  | Unresolved _ :: _ | [] -> []

let make_apply_before (eflag : bool) (i : int)
    (bindings : Constrexpr.constr_expr Tacexpr.with_bindings_arg list) :
    Ltac_plugin.Tacexpr.raw_tactic_expr =
  let bindings_before = List_utils.take i bindings in
  if List.length bindings_before > 0 then
    Tacexpr.TacAtom (TacApply (true, eflag, bindings_before, [])) |> CAst.make
  else Tacexpr.TacId [] |> CAst.make

let analyse_apply_binding ~(token : Coq.Limits.Token.t)
    ~(state_before : Coq.State.t) ~(eflag : bool)
    ~(bindings : Constrexpr.constr_expr Tacexpr.with_bindings_arg list)
    ~(i : int) (binding : Constrexpr.constr_expr Tacexpr.with_bindings_arg) :
    (application, Error.t) result =
  let _clear_flag, (lemma, _lemma_bindings) = binding in

  let* lemma_qualid, args =
    Constrexpr_utils.decompose_application lemma
    |> Option_utils.to_result
         ~none:(Error.string_to_or_error "Unsupported application expression")
  in

  let apply_before_tacexpr = make_apply_before eflag i bindings in

  let apply_before_str = Ltac.string_of_raw_tactic apply_before_tacexpr in

  let args_str = List.map Constrexpr_utils.constrexpr_to_string args in

  let lemma_name_str = Libnames.string_of_qualid lemma_qualid in
  let lemma_with_args_str =
    "(" ^ lemma_name_str ^ " " ^ String.concat " " args_str ^ ")"
  in

  let* ltac_node = build_ltac_node apply_before_str lemma_with_args_str in

  let* _, diags =
    Runner.run_node_with_diagnostics token state_before ltac_node
    |> Result.map_error fst
  in

  let* arguments =
    parse_diagnostic_into_apply_args lemma_name_str diags
    |> Option_utils.to_result
         ~none:
           (Error.string_to_or_error "Could not infer application arguments")
  in

  Ok { lemma = lemma_qualid; arguments }
