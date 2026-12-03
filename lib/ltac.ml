open Ltac_plugin

let ltac_tactic_extend_name : Vernacexpr.extend_name =
  {
    ext_plugin = Rocq_version.ltac_ext_plugin_name;
    ext_entry = "VernacSolve";
    ext_index = 0;
  }

let ltac_definition_extend_name : Vernacexpr.extend_name =
  {
    ext_plugin = Rocq_version.ltac_ext_plugin_name;
    ext_entry = "VernacDeclareTacticDefinition";
    ext_index = 0;
  }

let corelib_init_ltac_dirpath =
  (* DirPath.make expects components in reverse order. *)
  Names.DirPath.make
    [
      Names.Id.of_string "Ltac";
      Names.Id.of_string "Init";
      Names.Id.of_string "Corelib";
    ]

let corelib_init_ltac_modpath = Names.ModPath.MPfile corelib_init_ltac_dirpath

let get_raw_atomic_tactic_expr (t : Tacexpr.raw_tactic_expr) :
    Tacexpr.raw_atomic_tactic_expr option =
  match t.v with TacAtom expr -> Some expr | _ -> None

let get_alias_kername (t : Tacexpr.raw_tactic_expr) : Names.KerName.t option =
  match t.v with TacAlias (kn, _args) -> Some kn | _ -> None

let make_alias_kername (kername : Names.KerName.t)
    (args : Genarg.raw_generic_argument list) : Tacexpr.raw_tactic_expr =
  let gen_tactic_args =
    List.map (fun x -> Ltac_plugin.Tacexpr.TacGeneric (None, x)) args
  in
  Ltac_plugin.Tacexpr.TacAlias (kername, gen_tactic_args) |> CAst.make

let string_of_raw_tactic (tac : Ltac_plugin.Tacexpr.raw_tactic_expr) : string =
  let env = Global.env () in
  let evd = Evd.from_env env in
  Pptactic.pr_raw_tactic env evd tac |> Pp.string_of_ppcmds

let get_tac_generic_genarg
    (x : Ltac_plugin.Tacexpr.r_dispatch Ltac_plugin.Tacexpr.gen_tactic_arg) :
    Genarg.rlevel Genarg.generic_argument option =
  match x with Tacexpr.TacGeneric (_, genarg) -> Some genarg | _ -> None

let map_assert_constr_expr
    (f : Constrexpr.constr_expr -> Constrexpr.constr_expr)
    (tacexpr : Ltac_plugin.Tacexpr.raw_tactic_expr) :
    Ltac_plugin.Tacexpr.raw_tactic_expr =
  let open Ltac_plugin.Tacexpr in
  match tacexpr.v with
  | TacAtom (TacAssert (a, b, c, d, asrt)) ->
      let asrt_mapped = Constrexpr_map.constr_expr_map f asrt in
      if Constrexpr_ops.constr_expr_eq asrt asrt_mapped then tacexpr
      else
        CAst.make ?loc:tacexpr.loc
          (TacAtom (TacAssert (a, b, c, d, asrt_mapped)))
  | _ -> tacexpr

(* restrict mapping to the cut tactic, used to avoid a too general rewrite *)
(* restricted to terms *)
let map_cut_constr_expr (f : Constrexpr.constr_expr -> Constrexpr.constr_expr)
    (tacexpr : Ltac_plugin.Tacexpr.raw_tactic_expr) :
    Ltac_plugin.Tacexpr.raw_tactic_expr =
  let open Ltac_plugin.Tacexpr in
  match tacexpr.v with
  | TacArg (TacCall call_arg) -> (
      let call_qualid, args = call_arg.v in
      match (Libnames.string_of_qualid call_qualid, args) with
      | "cut", [ ConstrMayEval term ] ->
          let term =
            May_eval_view.map_term (Constrexpr_map.constr_expr_map f) term
          in
          let call_arg =
            CAst.make ?loc:call_arg.loc (call_qualid, [ ConstrMayEval term ])
          in
          CAst.make ?loc:tacexpr.loc (TacArg (TacCall call_arg))
      | _ -> tacexpr)
  | _ -> tacexpr

let map_bindings (f : Constrexpr.constr_expr -> Constrexpr.constr_expr)
    (bindings : Constrexpr.constr_expr Tactypes.bindings) :
    Constrexpr.constr_expr Tactypes.bindings =
  let map_constr = Constrexpr_map.constr_expr_map f in
  match bindings with
  | Tactypes.NoBindings -> Tactypes.NoBindings
  | Tactypes.ImplicitBindings args ->
      Tactypes.ImplicitBindings (List.map map_constr args)
  | Tactypes.ExplicitBindings args ->
      Tactypes.ExplicitBindings
        (List.map
           (fun (arg :
                  (Tactypes.quantified_hypothesis * Constrexpr.constr_expr)
                  CAst.t) ->
             let hyp, constr = arg.v in
             CAst.make ?loc:arg.loc (hyp, map_constr constr))
           args)

let map_bindings_list_arg (f : Constrexpr.constr_expr -> Constrexpr.constr_expr)
    (arg : Ltac_plugin.Tacexpr.r_dispatch Ltac_plugin.Tacexpr.gen_tactic_arg) :
    Ltac_plugin.Tacexpr.r_dispatch Ltac_plugin.Tacexpr.gen_tactic_arg =
  let open Ltac_plugin.Tacexpr in
  match arg with
  | TacGeneric (isquot, genarg) -> (
      match
        Raw_gen_args_converter.bindings_list_of_raw_generic_argument genarg
      with
      | Some bindings ->
          let mapped_bindings = List.map (map_bindings f) bindings in
          let atype = Genarg.Rawwit (Genarg.ListArg Tacarg.wit_bindings) in
          TacGeneric (isquot, Genarg.in_gen atype mapped_bindings)
      | None -> arg)
  | _ -> arg

let map_exists_constr_expr
    (f : Constrexpr.constr_expr -> Constrexpr.constr_expr)
    (tacexpr : Ltac_plugin.Tacexpr.raw_tactic_expr) :
    Ltac_plugin.Tacexpr.raw_tactic_expr =
  let open Ltac_plugin.Tacexpr in
  match tacexpr.v with
  | TacAlias (kername, args) ->
      let modpath, label = Names.KerName.repr kername in
      let label_string = Names.Label.to_string label in

      if
        Names.ModPath.equal modpath corelib_init_ltac_modpath
        && String.starts_with ~prefix:"exists" label_string
      then
        TacAlias (kername, List.map (map_bindings_list_arg f) args)
        |> CAst.make ?loc:tacexpr.loc
      else tacexpr
  | _ -> tacexpr

let split_tac_then (tacexpr : Ltac_plugin.Tacexpr.raw_tactic_expr) :
    ( Ltac_plugin.Tacexpr.raw_tactic_expr * Ltac_plugin.Tacexpr.raw_tactic_expr,
      Error.t )
    result =
  let open Ltac_plugin.Tacexpr in
  match tacexpr.v with
  | TacThen (a, b) -> Ok (a, b)
  | _ -> Error.string_to_or_error "Expected a TacThen"
