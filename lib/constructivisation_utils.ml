(* Ugly, temporary module, but ho well *)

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
