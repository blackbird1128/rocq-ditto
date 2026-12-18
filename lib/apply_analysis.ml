open Ltac_plugin

let ( let* ) = Result.bind

type application_argument =
  | Inferred of string
  | Supplied of Constrexpr.constr_expr
  | Unresolved of string

let pp_application_argument (fmt : Format.formatter) (x : application_argument)
    : unit =
  match x with
  | Inferred varname -> Format.fprintf fmt "Inferred (%S)" varname
  | Supplied varvalue ->
      Format.fprintf fmt "Supplied (%S)"
        (Constrexpr_utils.constrexpr_to_string varvalue)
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
    (diag : Lang.Diagnostic.t) : (application_argument list, Error.t) result =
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
        Ok (List.map parse_argument args)
    | _ -> Error.string_to_or_error "Error parsing lemma arguments"
  else
    Error.format_to_or_error "Malformed diagnostic: %S" tactic_diagnostic_repr

let set_provided_arguments (unbound_args : application_argument list)
    (apply_args : Constrexpr.constr_expr list) : application_argument list =
  let apply_args_mapped =
    List.map
      (fun arg -> (Constrexpr_utils.constrexpr_to_string arg, arg))
      apply_args
  in
  let rec aux acc = function
    | [] -> List.rev acc
    | arg :: tail -> (
        match arg with
        | Inferred varname -> (
            match
              List.find_opt
                (fun (apply_arg_str, _) -> String.equal apply_arg_str varname)
                apply_args_mapped
            with
            | Some (_, apply_arg) -> aux (Supplied apply_arg :: acc) tail
            | None -> aux (arg :: acc) tail)
        | _ -> aux (arg :: acc) tail)
  in
  aux [] unbound_args

let build_ltac_tacexpr (apply_prefix : string) (lemma_name : string) :
    (Tacexpr.raw_tactic_expr, Error.t) result =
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
  Syntax_node.string_to_raw_tactic_expr ltac

let rec fill_implicit_holes (args : application_argument list)
    (implicit : Constrexpr.constr_expr list) :
    (application_argument list, Error.t) result =
  match (args, implicit) with
  | args, [] -> Ok args
  | [], _ :: _ -> Error.string_to_or_error "Too much bindings provided"
  | Unresolved _ :: tail_args, imp :: tail_imp ->
      let* res = fill_implicit_holes tail_args tail_imp in
      Ok (Supplied imp :: res)
  | arg :: tail, _ ->
      let* res = fill_implicit_holes tail implicit in
      Ok (arg :: res)

let fill_explicit_holes (args : application_argument list)
    (explicit_binds : Constrexpr.constr_expr Tactypes.explicit_bindings) :
    (application_argument list, Error.t) result =
  let (named_pairs : (string * Constrexpr.constr_expr) list) =
    List.filter_map
      (fun (bind :
             (Tactypes.quantified_hypothesis * Constrexpr.constr_expr) CAst.t)
         ->
        let quantifed_hyp, value = bind.v in
        match quantifed_hyp with
        | AnonHyp _ -> None
        | NamedHyp ident -> Some (Names.Id.to_string ident.v, value))
      explicit_binds
  in
  let rec aux acc = function
    | [] -> List.rev acc
    | arg :: tail -> (
        match arg with
        | Unresolved var_name | Inferred var_name -> (
            match
              List.find_opt
                (fun (bind_name, _) -> String.equal bind_name var_name)
                named_pairs
            with
            | Some (_, bind_value) -> aux (Supplied bind_value :: acc) tail
            | None -> aux (arg :: acc) tail)
        | _ -> aux (arg :: acc) tail)
  in
  Ok (aux [] args)

let fill_args (args : application_argument list)
    (bindings : Constrexpr.constr_expr Tactypes.bindings) :
    (application_argument list, Error.t) result =
  match bindings with
  | NoBindings -> Ok args
  | ImplicitBindings implicit_binds -> fill_implicit_holes args implicit_binds
  | ExplicitBindings explicit_binds -> fill_explicit_holes args explicit_binds

let make_hole () :
    Constrexpr.constr_expr * Constrexpr.explicitation CAst.t option =
  (Constrexpr.CHole None |> CAst.make, None)

let make_argument (str_arg : string) :
    ( Constrexpr.constr_expr * Constrexpr.explicitation CAst.t option,
      Error.t )
    result =
  let* qualid =
    try Ok (Libnames.qualid_of_string str_arg)
    with _ ->
      Error.format_to_or_error "Invalid qualified identifier %S" str_arg
  in

  Ok (Constrexpr.CRef (qualid, None) |> CAst.make, None)

let rec explicit_arguments (args : application_argument list) :
    ( (Constrexpr.constr_expr * Constrexpr.explicitation CAst.t option) list,
      Error.t )
    result =
  match args with
  | Inferred value :: tail ->
      let* arg = make_argument value in
      let* tail_res = explicit_arguments tail in
      Ok (arg :: tail_res)
  | Supplied value :: tail ->
      let arg = (value, None) in
      let* tail_res = explicit_arguments tail in
      Ok (arg :: tail_res)
  | Unresolved _ :: _ | [] -> Ok []

let rec drop_trailing_unsupplied = function
  | (Inferred _ | Unresolved _) :: rest -> drop_trailing_unsupplied rest
  | args -> args

let required_arguments args =
  args |> List.rev |> drop_trailing_unsupplied |> List.rev

let supplied_arguments (args : application_argument list) :
    ( (Constrexpr.constr_expr * Constrexpr.explicitation CAst.t option) list,
      Error.t )
    result =
  let convert = function
    | Supplied expr -> Ok (expr, None)
    | Inferred _ -> Ok (make_hole ())
    | Unresolved _ ->
        Error.string_to_or_error "Unresolved premise before supplied argument"
  in
  required_arguments args |> List_utils.map_result convert

let make_apply_before (eflag : bool) (bindings_before : binding list) :
    Ltac_plugin.Tacexpr.raw_tactic_expr =
  match bindings_before with
  | [] -> Tacexpr.TacId [] |> CAst.make
  | _ ->
      Tacexpr.TacAtom (TacApply (true, eflag, bindings_before, [])) |> CAst.make

let make_apply_constrexpr (qualid : Libnames.qualid)
    (args :
      (Constrexpr.constr_expr * Constrexpr.explicitation CAst.t option) list) :
    Constrexpr.constr_expr =
  let apply_cref = Constrexpr.CRef (qualid, None) |> CAst.make in
  match args with
  | [] -> apply_cref
  | _ -> Constrexpr.CApp (apply_cref, args) |> CAst.make

let analyse_apply_binding
    ~(run_probe :
       Tacexpr.raw_tactic_expr -> (Lang.Diagnostic.t list, Error.t) result)
    ~(eflag : bool) ~(previous_bindings : binding list) (binding : binding) :
    (application list, Error.t) result =
  let _clear_flag, (lemma, _lemma_bindings) = binding in

  let* lemma_qualid, lemma_args =
    Constrexpr_utils.decompose_application lemma
    |> Option_utils.to_result
         ~none:(Error.string_to_or_error "Unsupported application expression")
  in

  let apply_before_tacexpr = make_apply_before eflag previous_bindings in

  let apply_before_str = Ltac.string_of_raw_tactic apply_before_tacexpr in

  let args_str = List.map Constrexpr_utils.constrexpr_to_string lemma_args in

  let lemma_name_str = Libnames.string_of_qualid lemma_qualid in
  let lemma_with_args_str =
    "(" ^ lemma_name_str ^ " " ^ String.concat " " args_str ^ ")"
  in

  let* ltac_tacexpr = build_ltac_tacexpr apply_before_str lemma_with_args_str in

  let* diags = run_probe ltac_tacexpr in

  let* arguments =
    List_utils.map_result
      (parse_diagnostic_into_apply_args lemma_name_str)
      diags
  in

  let applications =
    List.map
      (fun args ->
        let arguments = set_provided_arguments args lemma_args in
        { lemma = lemma_qualid; arguments })
      arguments
  in

  match applications with
  | [] -> Error.string_to_or_error "No applications inferred"
  | _ -> Ok applications
