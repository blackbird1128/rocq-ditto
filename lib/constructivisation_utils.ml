open Constrexpr_utils
(* Ugly, temporary module, but ho well *)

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

let all_constructive_tactic_kinds =
  List.init
    (max_constructive_tactic_kind - min_constructive_tactic_kind + 1)
    (fun i ->
      constructive_tactic_kind_of_enum (i + min_constructive_tactic_kind))
  |> List.map Option.get
(* TODO factor construction with cli.ml *)

let dummy_tactic_for_kind = function
  | Inner_pasch_full -> "destructC (by_inner_pasch A B C D X X X) as [I []]."
  | Inner_pasch_partial -> "destructC (by_inner_pasch A B C D X) as [I []]."
  | Segment_construction ->
      "destructC (by_segment_construction A B C D) as [I []]."
  | Eq_Dec_Points -> "destructC (by_eq_dec_points B C)."
  | DestructC_no_args -> "destructC H."
  | DestructC_with_args -> "destructC H as [HL|HR]."
  | ElimC_no_args -> "elimC H."
  | ApplyC -> "applyC (lower_dim)."
  | EapplyC -> "eapplyC (lower_dim)."
  | Nexists -> "nexists X."
  | AssertNN_named_no_args -> "assertNN (H: exists Q', betweenC B' Q' A)."
  | AssertNN_named_with_args ->
      "assertNN (H: exists Q', betweenC B' Q' A) by auto."

let compute_alias_kername (k : constructive_tactic_kind) :
    Names.KerName.t option =
  let s = dummy_tactic_for_kind k in
  match Syntax_node.string_to_raw_tactic_expr s with
  | Error _ -> None
  | Ok raw -> Ltac.get_alias_kername raw

let alias_kername_cache :
    (constructive_tactic_kind * Names.KerName.t option Lazy.t) list =
  List.map
    (fun kind -> (kind, lazy (compute_alias_kername kind)))
    all_constructive_tactic_kinds

let get_alias_kn (kind : constructive_tactic_kind) : Names.KerName.t option =
  match List.assoc_opt kind alias_kername_cache with
  | Some cached -> Lazy.force cached
  | None -> None

let map_raw_tactic_expr_steps_nodes
    (f :
      Ltac_plugin.Tacexpr.raw_tactic_expr -> Ltac_plugin.Tacexpr.raw_tactic_expr)
    (nodes : Syntax_node.t list) =
  List.filter_map (Transformation_utils.map_raw_tactic_expr_in_node f) nodes

let map_raw_tactic_expr_steps
    (f :
      Ltac_plugin.Tacexpr.raw_tactic_expr -> Ltac_plugin.Tacexpr.raw_tactic_expr)
    (doc : Rocq_document.t) : Transforming_step.t list =
  List.filter_map
    (Transformation_utils.map_raw_tactic_expr_in_node f)
    doc.elements

(* let chain_attach (init_anchor: Syntax_node.t) (nodes: Syntax_node.t) : Transforming_step.t list = *)

let attach_node_after_pred (doc : Rocq_document.t) (node : Syntax_node.t)
    ?(reverse = false) (pred : Syntax_node.t -> bool) :
    (Transforming_step.t list, Error.t) result =
  let pred_node_opt =
    if reverse then List_utils.find_last_opt pred doc.elements
    else List.find_opt pred doc.elements
  in
  match pred_node_opt with
  | Some pred_node -> Ok [ Attach (node, LineAfter, pred_node.id) ]
  | None ->
      Error.string_to_or_error
        "No node found to attach to with provided predicate"

let attach_node_after_pred_in_file (doc : Rocq_document.t)
    (node : Syntax_node.t) (filename : string) ?(reverse = false)
    (pred : Syntax_node.t -> bool) : (Transforming_step.t list, Error.t) result
    =
  if Filename.basename doc.filename = filename then
    attach_node_after_pred doc node ~reverse pred
  else Ok []

let attach_node_after_requires (doc : Rocq_document.t) (node : Syntax_node.t) :
    (Transforming_step.t list, Error.t) result =
  attach_node_after_pred doc node ~reverse:true Syntax_node.is_require

let attach_require_to_file (doc : Rocq_document.t) ~(require_text : string)
    (filename : string) : (Transforming_step.t list, Error.t) result =
  let ( let* ) = Result.bind in
  let* require_node =
    Syntax_node.syntax_node_of_string require_text Code_point.dummy
  in
  attach_node_after_pred_in_file doc require_node filename ~reverse:true
    Syntax_node.is_require

let is_constrexpr_destructC_special_case (c : Constrexpr.constr_expr) =
  if is_constrexpr_c_app_named c "inner_pasch" then true
  else if is_constrexpr_c_app_named c "segment_construction" then true
  else false

let constrexpr_to_destructC_fun_name (c : Constrexpr.constr_expr) (arity : int)
    =
  if is_constrexpr_c_app_named c "inner_pasch" && arity = 7 then
    get_alias_kn Inner_pasch_full
  else if is_constrexpr_c_app_named c "inner_pasch" && arity = 5 then
    get_alias_kn Inner_pasch_partial
  else if is_constrexpr_c_app_named c "segment_construction" then
    get_alias_kn Segment_construction
  else None

let make_destructC_specialized
    ?(intro_pattern :
       Constrexpr.constr_expr Tactypes.or_and_intro_pattern_expr CAst.t option)
    (c : Constrexpr.constr_expr) : Ltac_plugin.Tacexpr.raw_tactic_expr option =
  if is_constrexpr_destructC_special_case c then
    let fun_args =
      get_func_args c
      |> List.map Raw_gen_args_converter.raw_generic_argument_of_open_constr
    in
    let arity = List.length fun_args in
    match constrexpr_to_destructC_fun_name c arity with
    | Some kername -> (
        match intro_pattern with
        | Some intro_pattern ->
            let intro_pattern_arg =
              Raw_gen_args_converter
              .raw_generic_argument_of_or_and_intro_pattern intro_pattern
            in

            Some
              (Ltac.make_alias_kername kername
                 (fun_args @ [ intro_pattern_arg ]))
        | None ->
            Some
              (Ltac.make_alias_kername kername
                 [
                   c
                   |> Raw_gen_args_converter.raw_generic_argument_of_open_constr;
                 ]))
    | None -> None
  else None

let make_destructC
    ?(intro_pattern :
       Constrexpr.constr_expr Tactypes.or_and_intro_pattern_expr CAst.t option)
    (destruct_target : Genarg.raw_generic_argument) :
    Ltac_plugin.Tacexpr.raw_tactic_expr =
  match intro_pattern with
  | Some intro_pattern ->
      let intro_pattern_arg =
        Raw_gen_args_converter.raw_generic_argument_of_or_and_intro_pattern
          intro_pattern
      in
      let kername = get_alias_kn DestructC_with_args |> Option.get in
      Ltac.make_alias_kername kername [ destruct_target; intro_pattern_arg ]
  | None ->
      let kername = get_alias_kn DestructC_no_args |> Option.get in
      Ltac.make_alias_kername kername [ destruct_target ]

let make_applyC_specialized (is_eapply : bool) (term : Constrexpr.constr_expr) :
    Ltac_plugin.Tacexpr.raw_tactic_expr option =
  match
    get_fun_name_in_constrexpr term |> Option.map Libnames.string_of_qualid
  with
  | Some (("inner_pasch" | "segment_construction") as funname) ->
      let tactic_kind = if is_eapply then EapplyC else ApplyC in
      let kername = get_alias_kn tactic_kind |> Option.get in
      let renamed_term =
        Constrexpr_utils.replace_fun_name_in_constrexpr funname
          ("by_" ^ funname) term
      in
      let open_constr_arg =
        Raw_gen_args_converter.raw_generic_argument_of_open_constr renamed_term
      in
      Some (Ltac.make_alias_kername kername [ open_constr_arg ])
  | _ -> None

let get_applyc_kername (is_eapply : bool) (arity : int) : Names.KerName.t option
    =
  let arity_as_params = String.concat " , " (List.init arity (fun _ -> "A")) in
  let apply_cons_fun_str = if is_eapply then "eapplyC " else "applyC " in
  let apply_cons_repr = apply_cons_fun_str ^ arity_as_params ^ "." in
  match Syntax_node.string_to_raw_tactic_expr apply_cons_repr with
  | Error _ -> None
  | Ok raw -> Ltac.get_alias_kername raw

let make_applyC (is_eapply : bool) (terms : Constrexpr.constr_expr list) :
    Ltac_plugin.Tacexpr.raw_tactic_expr option =
  let arity = List.length terms in
  match get_applyc_kername is_eapply arity with
  | Some kername ->
      let mapped_args =
        List.map Raw_gen_args_converter.raw_generic_argument_of_open_constr
          terms
      in
      Some (Ltac.make_alias_kername kername mapped_args)
  | None -> None

let get_intros_cons_kername (arity : int) : Names.KerName.t option =
  let arity_as_params = String.concat " " (List.init arity (fun _ -> "A")) in
  let intros_cons_repr = "introsC " ^ arity_as_params ^ "." in

  match Syntax_node.string_to_raw_tactic_expr intros_cons_repr with
  | Error _ -> None
  | Ok raw -> Ltac.get_alias_kername raw

let is_introsC (kername : Names.KerName.t)
    (args :
      Ltac_plugin.Tacexpr.r_dispatch Ltac_plugin.Tacexpr.gen_tactic_arg list) :
    bool =
  let arity = List.length args in
  let matching_kername = get_intros_cons_kername arity in
  Option.equal Names.KerName.equal (Some kername) matching_kername

let tactype_bindings_to_constrexpr
    (binding : Constrexpr.constr_expr Tactypes.bindings) :
    Constrexpr.constr_expr option =
  match binding with
  | Tactypes.ImplicitBindings [ binding ] ->
      Some binding (* HACK: only extract a single binding for now *)
  | Tactypes.ImplicitBindings _ -> None
  | Tactypes.ExplicitBindings _ -> None (* HACK: Not treated yet *)
  | Tactypes.NoBindings -> None

let make_exists (bindings : Constrexpr.constr_expr Tactypes.bindings list) :
    Ltac_plugin.Tacexpr.raw_tactic_expr option =
  let bindings_arg =
    Raw_gen_args_converter.raw_generic_argument_of_bindings_list bindings
  in
  match Lazy.force Syntax_node.exists_alias_kername with
  | Some exists_kername ->
      Some (Ltac.make_alias_kername exists_kername [ bindings_arg ])
  | None -> None

let make_nexists (binding : Constrexpr.constr_expr Tactypes.bindings) :
    Ltac_plugin.Tacexpr.raw_tactic_expr option =
  let kername = get_alias_kn Nexists |> Option.get in

  match tactype_bindings_to_constrexpr binding with
  | Some expr ->
      let binding_arg =
        Raw_gen_args_converter.raw_generic_argument_of_uconstr expr
      in
      Some (Ltac.make_alias_kername kername [ binding_arg ])
  | None -> None

let replace_exists_by_nexists (exists_tac : Ltac_plugin.Tacexpr.raw_tactic_expr)
    : Ltac_plugin.Tacexpr.raw_tactic_expr =
  match exists_tac.v with
  | Ltac_plugin.Tacexpr.TacAlias (kn, args) -> (
      match Lazy.force Syntax_node.exists_alias_kername with
      | Some expected when Names.KerName.equal kn expected -> (
          match args with
          | [ Ltac_plugin.Tacexpr.TacGeneric (_, arg) ] -> (
              match
                Raw_gen_args_converter.bindings_list_of_raw_generic_argument arg
              with
              | Some [ binding ] -> (
                  match make_nexists binding with
                  | Some nexists -> nexists
                  | None -> exists_tac)
              | Some (first_binding :: rest) -> (
                  match make_nexists first_binding with
                  | Some nexists -> (
                      match make_exists rest with
                      | Some exists_rest ->
                          CAst.make
                            (Ltac_plugin.Tacexpr.TacThen (nexists, exists_rest))
                      | None -> exists_tac)
                  | None ->
                      exists_tac
                      (* HACK: for now ignore multiple arguments exists *))
              | _ -> exists_tac)
          | _ -> exists_tac)
      | _ -> exists_tac)
  | _ -> exists_tac

let make_introsC
    (patterns : Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t list)
    : Ltac_plugin.Tacexpr.raw_tactic_expr option =
  let arity =
    match patterns with
    | [ { v = Tactypes.IntroForthcoming false; _ } ] -> 0
    | _ -> List.length patterns
  in
  (* annoyingly, "intros." is parsed as a list with a single argument: Tactypes.IntroForthcoming false *)
  match get_intros_cons_kername arity with
  | Some intros_kername ->
      if arity > 0 then
        let mapped_args =
          List.map Raw_gen_args_converter.raw_generic_argument_of_intro_pattern
            patterns
        in
        Some (Ltac.make_alias_kername intros_kername mapped_args)
      else Some (Ltac.make_alias_kername intros_kername [])
  | None -> None

let is_intros_then_starts_with_exists (node : Syntax_node.t) : bool =
  match Syntax_node.split_tac_then_node node with
  | Ok (init_a, rest) ->
      let b =
        match Syntax_node.split_tac_then_node init_a with
        | Ok (_, b) -> b
        | Error _ -> rest
      in

      let a =
        match Syntax_node.split_tac_then_node init_a with
        | Ok (a_split, _) -> a_split
        | Error _ -> init_a
      in

      Syntax_node.is_intros a && Syntax_node.is_exists b
  | Error _ -> false

let get_first_and_next (node : Syntax_node.t) :
    (Syntax_node.t * Syntax_node.t) option =
  match Syntax_node.split_tac_then_node node with
  | Ok (init_a, rest) ->
      let b =
        match Syntax_node.split_tac_then_node init_a with
        | Ok (_, b) -> b
        | Error _ -> rest
      in

      let a =
        match Syntax_node.split_tac_then_node init_a with
        | Ok (a_split, _) -> a_split
        | Error _ -> init_a
      in
      Some (a, b)
  | Error _ -> None

let get_first_two_and_rest (node : Syntax_node.t) :
    (Syntax_node.t * Syntax_node.t * Syntax_node.t) option =
  let split = Syntax_node.split_tac_then_node in
  match split node with
  | Error _ -> None
  | Ok (left, right) -> (
      match split left with
      | Ok (a, b) -> Some (a, b, right)
      | Error _ -> (
          match split right with
          | Ok (b, c) -> Some (left, b, c)
          | Error _ -> None))
