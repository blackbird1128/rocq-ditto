open Sexplib.Sexp
open Ltac_plugin

let raw_tactic_expr_of_raw_generic_argument (arg : Genarg.raw_generic_argument)
    : Tacexpr.raw_tactic_expr option =
  let atype = Genarg.Rawwit Tacarg.wit_tactic in
  if Genarg.has_type arg atype then Some (Genarg.out_gen atype arg) else None

let raw_generic_argument_of_raw_tactic_expr (arg : Tacexpr.raw_tactic_expr) :
    Genarg.raw_generic_argument =
  let atype = Genarg.Rawwit Tacarg.wit_tactic in
  Genarg.in_gen atype arg

let tacdef_bodies_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Tacexpr.tacdef_body list option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit";
            List
              [
                Atom "ListArg";
                List [ Atom "ExtraArg"; Atom "ltac_tacdef_body" ];
              ];
          ];
        List rems;
      ] ->
      Some (List.map Serlib_ltac.Ser_tacexpr.tacdef_body_of_sexp rems)
  | _ -> None

let raw_generic_argument_of_tacdef_bodies (td_bodies : Tacexpr.tacdef_body list)
    =
  Serlib.Ser_genarg.raw_generic_argument_of_sexp
    (List
       [
         Atom "GenArg";
         List
           [
             Atom "Rawwit";
             List
               [
                 Atom "ListArg";
                 List [ Atom "ExtraArg"; Atom "ltac_tacdef_body" ];
               ];
           ];
         List (List.map Serlib_ltac.Ser_tacexpr.sexp_of_tacdef_body td_bodies);
       ])

let constr_expr_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Constrexpr.constr_expr option =
  let atype_constr = Genarg.Rawwit Stdarg.wit_constr in
  let atype_uconstr = Genarg.Rawwit Stdarg.wit_uconstr in
  if Genarg.has_type arg atype_constr then
    Some (Genarg.out_gen atype_constr arg)
  else if Genarg.has_type arg atype_uconstr then
    Some (Genarg.out_gen atype_uconstr arg)
  else None

let constr_expr_list_of_raw_generic_argument (arg : Genarg.raw_generic_argument)
    : Constrexpr.constr_expr list option =
  let atype = Genarg.Rawwit (Genarg.ListArg Stdarg.wit_constr) in
  if Genarg.has_type arg atype then Some (Genarg.out_gen atype arg) else None

let intro_pattern_list_of_raw_generic_argument
    (arg : Genarg.raw_generic_argument) : Tacexpr.intro_pattern list option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit";
            List
              [
                Atom "ListArg";
                List [ Atom "ExtraArg"; Atom "simple_intropattern" ];
              ];
          ];
        List rems;
      ] ->
      Some (List.map Serlib_ltac.Ser_tacexpr.intro_pattern_of_sexp rems)
  | _ -> None

let intro_pattern_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t option =
  let atype = Genarg.Rawwit Tacarg.wit_simple_intropattern in
  if Genarg.has_type arg atype then Some (Genarg.out_gen atype arg) else None

let raw_generic_argument_of_intro_pattern
    (intro_pattern : Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t)
    : Genarg.raw_generic_argument =
  let atype = Genarg.Rawwit Tacarg.wit_simple_intropattern in
  Genarg.in_gen atype intro_pattern

let open_constr_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Constrexpr.constr_expr option =
  let atype = Genarg.Rawwit Stdarg.wit_open_constr in
  if Genarg.has_type arg atype then Some (Genarg.out_gen atype arg) else None

let raw_generic_argument_of_open_constr (open_constr : Constrexpr.constr_expr) :
    Genarg.raw_generic_argument =
  let atype = Genarg.Rawwit Stdarg.wit_open_constr in
  Genarg.in_gen atype open_constr

let raw_generic_argument_of_or_and_intro_pattern
    (pattern : Constrexpr.constr_expr Tactypes.or_and_intro_pattern_expr CAst.t)
    : Genarg.raw_generic_argument =
  let intro_pattern_action_expr = Tactypes.IntroOrAndPattern pattern.v in
  let intro_pattern_expr =
    Tactypes.IntroAction intro_pattern_action_expr |> CAst.make
  in

  raw_generic_argument_of_intro_pattern intro_pattern_expr

let raw_generic_argument_of_lident (ident : Names.lident) :
    Genarg.raw_generic_argument =
  let ident_constrexpr =
    Constrexpr.CRef (Libnames.qualid_of_lident ident, None) |> CAst.make
  in
  raw_generic_argument_of_open_constr ident_constrexpr

let destruction_arg_of_raw_generic_argument (arg : Genarg.raw_generic_argument)
    :
    (Constrexpr.constr_expr * 'a Tactypes.bindings)
    Serlib.Ser_tactics.destruction_arg
    option =
  let open Sexplib.Sexp in
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "destruction_arg" ] ];
        rems;
      ] ->
      let arg_parser = function
        | List [ _; expr ] ->
            (Serlib.Ser_constrexpr.constr_expr_of_sexp expr, Tactypes.NoBindings)
        | _ -> failwith "TODO"
      in
      Some (Serlib.Ser_tactics.destruction_arg_of_sexp arg_parser rems)
  | _ -> None

let clause_expr_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Tacexpr.t_nam CAst.t Locus.clause_expr option =
  let open Sexplib.Sexp in
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "in_clause" ] ];
        rems;
      ] ->
      Some
        (Serlib.Ser_locus.clause_expr_of_sexp
           (Serlib.Ser_cAst.t_of_sexp Serlib.Ser_names.Id.t_of_sexp)
           rems)
  | _ -> None

let bindings_list_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Constrexpr.constr_expr Tactypes.bindings list option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit";
            List [ Atom "ListArg"; List [ Atom "ExtraArg"; Atom "bindings" ] ];
          ];
        List rems;
      ] ->
      Some
        (List.map
           (Serlib.Ser_tactypes.bindings_of_sexp
              Serlib.Ser_constrexpr.constr_expr_of_sexp)
           rems)
  | _ -> None

let raw_generic_argument_of_bindings_list
    (bindings : Constrexpr.constr_expr Tactypes.bindings list) :
    Genarg.raw_generic_argument =
  let atype = Genarg.Rawwit (Genarg.ListArg Tacarg.wit_bindings) in
  Genarg.in_gen atype bindings

let id_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Tacexpr.t_nam option =
  let atype = Genarg.Rawwit Stdarg.wit_ident in
  if Genarg.has_type arg atype then Some (Genarg.out_gen atype arg) else None

let raw_generic_argument_of_id (arg : Tacexpr.t_nam) :
    Genarg.raw_generic_argument =
  let atype = Genarg.Rawwit Stdarg.wit_ident in
  Genarg.in_gen atype arg

let hyp_list_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Tacexpr.t_nam CAst.t list option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit";
            List [ Atom "ListArg"; List [ Atom "ExtraArg"; Atom "hyp" ] ];
          ];
        List rems;
      ] ->
      Some
        (List.map
           (Serlib.Ser_cAst.t_of_sexp Serlib.Ser_names.Id.t_of_sexp)
           rems)
  | _ -> None

let hyp_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Tacexpr.t_nam CAst.t option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "hyp" ] ];
        rems;
      ] ->
      Some (Serlib.Ser_cAst.t_of_sexp Serlib.Ser_names.Id.t_of_sexp rems)
  | _ -> None

let nat_or_var_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    int Locus.or_var list option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit";
            List [ Atom "OptArg"; List [ Atom "ExtraArg"; Atom "nat_or_var" ] ];
          ];
        List rems;
      ] ->
      Some
        (List.map
           (Serlib.Ser_locus.or_var_of_sexp Sexplib.Std.int_of_sexp)
           rems)
  | _ -> None

let auto_using_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Constrexpr.constr_expr list option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "auto_using" ] ];
        List rems;
      ] ->
      Some (List.map Serlib.Ser_constrexpr.constr_expr_of_sexp rems)
  | _ -> None

let ltac_use_default_of_raw_generic_argument (arg : Genarg.raw_generic_argument)
    : bool option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "ltac_use_default" ] ];
        rems;
      ] ->
      Some (Sexplib.Std.bool_of_sexp rems)
  | _ -> None

let raw_generic_argument_of_ltac_use_default (use_default : bool) :
    Genarg.raw_generic_argument =
  Serlib.Ser_genarg.raw_generic_argument_of_sexp
    (List
       [
         Atom "GenArg";
         List
           [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "ltac_use_default" ] ];
         Sexplib.Std.sexp_of_bool use_default;
       ])

let ltac_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Tacexpr.raw_tactic_expr option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "ltac" ] ];
        rems;
      ] ->
      Some (Serlib_ltac.Ser_tacexpr.raw_tactic_expr_of_sexp rems)
  | _ -> None

let hintbases_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    string list option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "hintbases" ] ];
        List [ List rems ];
      ] ->
      Some (List.map Sexplib.Std.string_of_sexp rems)
  | _ -> None

let string_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    string option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "string" ] ];
        rems;
      ] ->
      Some (Sexplib.Std.string_of_sexp rems)
  | _ -> None

let ref_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Libnames.qualid option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "ref" ] ];
        rems;
      ] ->
      Some (Serlib.Ser_libnames.qualid_of_sexp rems)
  | _ -> None

let ref_list_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Libnames.qualid list option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit";
            List [ Atom "ListArg"; List [ Atom "ExtraArg"; Atom "ref" ] ];
          ];
        List rems;
      ] ->
      Some (List.map Serlib.Ser_libnames.qualid_of_sexp rems)
  | _ -> None

let opt_string_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    string option option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit";
            List [ Atom "OptArg"; List [ Atom "ExtraArg"; Atom "string" ] ];
          ];
        rems;
      ] ->
      Some (Sexplib.Std.option_of_sexp Sexplib.Std.string_of_sexp rems)
  | _ -> None

let by_arg_tac_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Tacexpr.raw_tactic_expr list option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "by_arg_tac" ] ];
        List rems;
      ] ->
      Some (List.map Serlib_ltac.Ser_tacexpr.raw_tactic_expr_of_sexp rems)
  | _ -> None

let clause_dft_concl_of_raw_generic_argument (arg : Genarg.raw_generic_argument)
    : Tacexpr.t_nam CAst.t Locus.clause_expr option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "clause_dft_concl" ] ];
        rems;
      ] ->
      Some
        (Serlib.Ser_locus.clause_expr_of_sexp
           (Serlib.Ser_cAst.t_of_sexp Serlib.Ser_names.Id.t_of_sexp)
           rems)
  | _ -> None

let constr_with_bindings_of_raw_generic_argument
    (arg : Genarg.raw_generic_argument) :
    Constrexpr.constr_expr Serlib.Ser_tactypes.with_bindings option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "constr_with_bindings" ];
          ];
        rems;
      ] ->
      Some
        (Serlib.Ser_tactypes.with_bindings_of_sexp
           Serlib.Ser_constrexpr.constr_expr_of_sexp rems)
  | _ -> None

let rename_idents_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    (Tacexpr.t_nam * Tacexpr.t_nam) list option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit";
            List [ Atom "ListArg"; List [ Atom "ExtraArg"; Atom "rename" ] ];
          ];
        List rems;
      ] ->
      Some
        (List.map
           (Sexplib.Conv.pair_of_sexp Serlib.Ser_names.Id.t_of_sexp
              Serlib.Ser_names.Id.t_of_sexp)
           rems)
  | _ -> None

let ltac_production_item_of_raw_generic_argument
    (arg : Genarg.raw_generic_argument) :
    unit Pptactic.grammar_tactic_prod_item_expr list option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit";
            List
              [
                Atom "ListArg";
                List [ Atom "ExtraArg"; Atom "ltac_production_item" ];
              ];
          ];
        List rems;
      ] ->
      Some
        (List.map
           (Serlib_ltac.Ser_tacentries.grammar_tactic_prod_item_expr_of_sexp
              (fun _ -> (* TODO *) ()))
           rems)
  | _ -> None

let ltac_tactic_level_of_raw_generic_argument
    (arg : Genarg.raw_generic_argument) : int option option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List [ Atom "Rawwit"; List [ Atom "OptArg"; Atom "ltac_tactic_level" ] ];
        rems;
      ] ->
      Some (Sexplib.Std.option_of_sexp Sexplib.Std.int_of_sexp rems)
  | _ -> None

let test_lpar_id_colon_of_raw_generic_argument
    (arg : Genarg.raw_generic_argument) =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [ Atom "Rawwit"; List [ Atom "ExtraArg"; Atom "test_lpar_id_colon" ] ];
        rems;
      ] ->
      Some (Sexplib.Std.unit_of_sexp rems)
  | _ -> None

let raw_generic_argument_of_uconstr (term : Constrexpr.constr_expr) :
    Genarg.raw_generic_argument =
  let witness = Genarg.Rawwit Stdarg.wit_uconstr in
  Genarg.in_gen witness term

let uconstr_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Constrexpr.constr_expr option =
  let witness = Genarg.Rawwit Stdarg.wit_uconstr in
  if Genarg.has_type arg witness then Some (Genarg.out_gen witness arg)
  else None

let lconstr_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Constrexpr.constr_expr option =
  let witness = Genarg.rawwit Ltac_plugin.Extraargs.wit_lconstr in
  if Genarg.has_type arg witness then Some (Genarg.out_gen witness arg)
  else None

let raw_generic_argument_of_lconstr (lconstr : Constrexpr.constr_expr) :
    Genarg.raw_generic_argument =
  let witness = Genarg.rawwit Ltac_plugin.Extraargs.wit_lconstr in
  Genarg.in_gen witness lconstr

let ltac_selector_of_raw_generic_argument (arg : Genarg.raw_generic_argument) :
    Goal_select_view.t option option =
  match Serlib.Ser_genarg.sexp_of_raw_generic_argument arg with
  | List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit";
            List
              [ Atom "OptArg"; List [ Atom "ExtraArg"; Atom "ltac_selector" ] ];
          ];
        rems;
      ] ->
      Some
        (Sexplib.Std.option_of_sexp Serlib.Ser_goal_select.t_of_sexp rems
        |> Option.map Goal_select_view.make)
  | _ -> None

let raw_generic_argument_of_ltac_selector (sel : Goal_select_view.t option) :
    Genarg.raw_generic_argument =
  let rems =
    Sexplib.Std.sexp_of_option Serlib.Ser_goal_select.sexp_of_t
      (Option.map Goal_select_view.to_goal_select sel)
  in
  let sexp =
    Sexplib.Sexp.List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit";
            List
              [ Atom "OptArg"; List [ Atom "ExtraArg"; Atom "ltac_selector" ] ];
          ];
        rems;
      ]
  in
  Serlib.Ser_genarg.raw_generic_argument_of_sexp sexp

type ltac_command = {
  selector : Goal_select_view.t option;
  info_level : int option;
  raw_tactic_expr : Ltac_plugin.Tacexpr.raw_tactic_expr;
  use_default : bool;
}

let raw_generic_argument_of_ltac_info (info : int) : Genarg.raw_generic_argument
    =
  let witness = Genarg.Rawwit G_ltac.wit_ltac_info in
  Genarg.in_gen witness info

let raw_generic_argument_to_ltac_info (arg : Genarg.raw_generic_argument) :
    int option =
  let witness = Genarg.Rawwit G_ltac.wit_ltac_info in
  if Genarg.has_type arg witness then Some (Genarg.out_gen witness arg)
  else None

let raw_arguments_to_goal_selector (args : Genarg.raw_generic_argument list) :
    Goal_select_view.t option =
  match args with
  | [ arg0; _; _; _ ] ->
      Option.flatten (ltac_selector_of_raw_generic_argument arg0)
  | _ -> None

let raw_arguments_to_raw_tactic_expr (args : Genarg.raw_generic_argument list) :
    Ltac_plugin.Tacexpr.raw_tactic_expr option =
  match args with
  | [ _; _; arg; _ ] -> raw_tactic_expr_of_raw_generic_argument arg
  | _ -> None

let raw_arguments_to_tacdef_bodies (args : Genarg.raw_generic_argument list) :
    Ltac_plugin.Tacexpr.tacdef_body list option =
  match args with
  | [ arg ] -> tacdef_bodies_of_raw_generic_argument arg
  | _ -> None

let raw_generic_argument_of_empty_ltac_info () : Genarg.raw_generic_argument =
  let sexp =
    List
      [
        Atom "GenArg";
        List
          [
            Atom "Rawwit";
            List [ Atom "OptArg"; List [ Atom "ExtraArg"; Atom "ltac_info" ] ];
          ];
        List [];
      ]
  in

  Serlib.Ser_genarg.raw_generic_argument_of_sexp sexp

let raw_arguments_to_ltac_command (args : Genarg.raw_generic_argument list) :
    ltac_command option =
  match args with
  | [ selector_arg; info_level_arg; raw_tactic_arg; use_default_arg ] ->
      let selector =
        Option.get (ltac_selector_of_raw_generic_argument selector_arg)
      in

      let info_level = raw_generic_argument_to_ltac_info info_level_arg in

      let raw_tactic_expr =
        Option.get (raw_tactic_expr_of_raw_generic_argument raw_tactic_arg)
      in
      let use_default =
        Option.get (ltac_use_default_of_raw_generic_argument use_default_arg)
      in
      Some { selector; info_level; raw_tactic_expr; use_default }
  | _ -> None

let ltac_command_to_raw_generic_arguments (command : ltac_command) :
    Genarg.raw_generic_argument list =
  let selector_arg = raw_generic_argument_of_ltac_selector command.selector in
  let info_arg =
    match command.info_level with
    | None -> raw_generic_argument_of_empty_ltac_info ()
    | Some info_level -> raw_generic_argument_of_ltac_info info_level
  in

  let raw_tactic_expr_arg =
    raw_generic_argument_of_raw_tactic_expr command.raw_tactic_expr
  in

  let use_default_arg =
    raw_generic_argument_of_ltac_use_default command.use_default
  in

  [ selector_arg; info_arg; raw_tactic_expr_arg; use_default_arg ]
