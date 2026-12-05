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

let raw_genarg_from_intro_pattern
    (pattern : Constrexpr.constr_expr Tactypes.or_and_intro_pattern_expr CAst.t)
    : Genarg.raw_generic_argument =
  let intro_pattern_action_expr = Tactypes.IntroOrAndPattern pattern.v in
  let intro_pattern_expr =
    Tactypes.IntroAction intro_pattern_action_expr |> CAst.make
  in

  Raw_gen_args_converter.raw_generic_argument_of_intro_pattern
    intro_pattern_expr

let raw_genarg_from_lident (ident : Names.lident) : Genarg.raw_generic_argument
    =
  let ident_constrexpr =
    Constrexpr.CRef (Libnames.qualid_of_lident ident, None) |> CAst.make
  in
  Raw_gen_args_converter.raw_generic_argument_of_open_constr ident_constrexpr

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
              raw_genarg_from_intro_pattern intro_pattern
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
      let intro_pattern_arg = raw_genarg_from_intro_pattern intro_pattern in
      let kername = get_alias_kn DestructC_with_args |> Option.get in
      Ltac.make_alias_kername kername [ destruct_target; intro_pattern_arg ]
  | None ->
      let kername = get_alias_kn DestructC_no_args |> Option.get in
      Ltac.make_alias_kername kername [ destruct_target ]

let get_intros_cons_kername (arity : int) : Names.KerName.t option =
  let arity_as_params = String.concat " " (List.init arity (fun _ -> "A")) in
  let intros_cons_repr = "introsC " ^ arity_as_params ^ "." in

  match Syntax_node.string_to_raw_tactic_expr intros_cons_repr with
  | Error _ -> None
  | Ok raw -> Ltac.get_alias_kername raw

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

let is_conclusion_coplanar (p : Proof.t) : bool =
  let statement_opt = Proof.get_constr_expr p in
  match statement_opt with
  | Some statement -> (
      let conclusion_opt = Constrexpr_utils.get_conclusion statement in
      match conclusion_opt with
      | Some conclusion ->
          Constrexpr_utils.is_constrexpr_c_app_named conclusion "Coplanar"
      | None -> false)
  | None -> false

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
