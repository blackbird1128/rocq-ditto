open Syntax_node
open Transforming_step

let ( let* ) = Result.bind

type t = {
  filename : string;
  elements : Syntax_node.t list;
  document_repr : string;
  root_state : Coq.State.t;
}

type remove_method = LeaveBlank | ShiftNode
type shift_method = ShiftVertically | ShiftHorizontally

let pp (fmt : Format.formatter) (doc : t) : unit =
  Format.fprintf fmt "filename: %s@ " doc.filename;
  Format.fprintf fmt "elements:@ ";

  List.iter
    (fun node ->
      Format.fprintf fmt "%a %s@ " Code_range.pp node.range (repr node))
      (* see to add id maybe ? *)
    doc.elements;

  Format.fprintf fmt "document repr: %s" doc.document_repr

type proof_state = OutsideProof | InsideProof of Syntax_node.t list

let get_proofs (doc : t) : (Proof.t list, Error.t) result =
  let* proofs, _ =
    List_utils.fold_left_result
      (fun (proofs_acc, cur_state) x ->
        if Syntax_node.can_open_proof x then Ok (proofs_acc, InsideProof [ x ])
        else if Syntax_node.can_close_proof x then
          match cur_state with
          | OutsideProof ->
              Ok (proofs_acc, OutsideProof)
              (* TODO: proper handling of Program and Obligation *)
          | InsideProof cur_proof_acc ->
              let* proof = Proof.of_nodes (List.rev (x :: cur_proof_acc)) in
              Ok (proof :: proofs_acc, OutsideProof)
        else
          match cur_state with
          | OutsideProof -> Ok (proofs_acc, OutsideProof)
          | InsideProof cur_proof_acc ->
              Ok (proofs_acc, InsideProof (x :: cur_proof_acc)))
      ([], OutsideProof) doc.elements
  in
  Ok (List.rev proofs)

let get_proofs_named (doc : t) (names : string list) :
    (Proof.t list, Error.t) result =
  let* proofs = get_proofs doc in
  Ok
    (List.filter
       (fun p ->
         let name = Proof.get_proof_name p |> Option.map Names.Id.to_string in
         List.exists (fun x -> Option.equal String.equal name (Some x)) names)
       proofs)

let range_contains_node (container : Syntax_node.t) (candidate : Syntax_node.t)
    : bool =
  Code_range.range_contains_other ~container:container.range candidate.range

(** requires: [nodes] to be sorted *)
let remove_contained_nodes (nodes : Syntax_node.t list) : Syntax_node.t list =
  let rec merge_aux (acc : Syntax_node.t list) (nodes : Syntax_node.t list) =
    match nodes with
    | [] -> List.rev acc
    | curr_node :: rest -> (
        match acc with
        | acc_node :: _ when range_contains_node acc_node curr_node ->
            merge_aux acc rest
        | _ -> merge_aux (curr_node :: acc) rest)
  in
  merge_aux [] nodes

let parse_document (doc : Fleche.Doc.t) : (t, Error.t) result =
  let document_repr = doc.contents.raw in
  let filename = Lang.LUri.File.to_string_uri doc.uri in

  let ast_nodes =
    List.filter_map
      (fun elem ->
        match Fleche.Doc.Node.ast elem with
        | Some _ -> Some (Syntax_node.of_doc_node document_repr elem)
        | None -> None)
      doc.nodes
  in

  let* comments = Comment_scanner.get_comments document_repr in

  let* comments_nodes =
    List_utils.map_result
      (fun (content, start) -> Syntax_node.comment_of_string content start)
      comments
  in

  let all_nodes =
    remove_contained_nodes
      (List.sort Syntax_node.compare (ast_nodes @ comments_nodes))
  in

  Ok { elements = all_nodes; document_repr; filename; root_state = doc.root }

let dump_sorted_elements_to_string ?(initial_capacity = 256)
    (sorted : Syntax_node.t list) : (string, Error.t) result =
  let append_first (buf : Buffer.t) (node : Syntax_node.t) : unit =
    Buffer.add_string buf (Layout.prefix_before node.range.start);
    Buffer.add_string buf (Syntax_node.repr node)
  in

  let rec aux (nodes : Syntax_node.t list) (buf : Buffer.t)
      (prev : Syntax_node.t) : (string, Error.t) result =
    match nodes with
    | [] -> Ok (Buffer.contents buf)
    | node :: tail ->
        let* gap = Layout.gap_between prev.range node.range in
        Buffer.add_string buf gap;
        Buffer.add_string buf (Syntax_node.repr node);
        aux tail buf node
  in

  match sorted with
  | [] -> Ok ""
  | first :: tail ->
      let buf = Buffer.create initial_capacity in
      append_first buf first;
      aux tail buf first

let dump_elements_to_string (elements : Syntax_node.t list) :
    (string, Error.t) result =
  let sorted = List.sort Syntax_node.compare elements in
  dump_sorted_elements_to_string sorted

let dump_to_string (doc : t) : (string, Error.t) result =
  (* For now, this is maintained by every other functions *)
  Ok doc.document_repr

let parse_template_string (content : string) :
    (Syntax_node.t list, Error.t) result =
  let* asts = Syntax_node.generate_ast content in
  let _, reversed_nodes =
    List.fold_left
      (fun (positiion, nodes) ast ->
        let node = Syntax_node.of_coq_ast (Coq.Ast.of_coq ast) positiion in
        let next = Code_point.advance_by_text node.range.end_ "\n" in
        (next, node :: nodes))
      (Code_point.origin, []) asts
  in
  Ok (List.rev reversed_nodes)

let parse_template ~(root_state : Coq.State.t) (filename : string) :
    (t, Error.t) result =
  let raw = In_channel.with_open_bin filename In_channel.input_all in
  let* elements = parse_template_string raw in
  let* document_repr = dump_elements_to_string elements in
  Ok { filename; elements; document_repr; root_state }

let element_with_id_opt (element_id : Uuidm.t) (doc : t) : Syntax_node.t option
    =
  List.find_opt (fun elem -> Uuidm.equal elem.id element_id) doc.elements

let proof_with_id_opt (proof_id : Uuidm.t) (doc : t) :
    (Proof.t option, Error.t) result =
  let* proofs = get_proofs doc in
  Ok
    (List.find_opt
       (fun (elem : Proof.t) -> Uuidm.equal elem.opening.id proof_id)
       proofs)

let proof_with_name_opt (proof_name : string) (doc : t) :
    (Proof.t option, Error.t) result =
  let* proofs = get_proofs doc in
  Ok
    (List.find_opt
       (fun proof ->
         match Proof.get_proof_name proof with
         | Some name -> Names.Id.to_string name = proof_name
         | None -> false)
       proofs)

let get_ltac_outside_proofs (doc : t) : (Syntax_node.t list, Error.t) result =
  let rec scan (in_proof : bool) (acc : Syntax_node.t list) = function
    | [] -> List.rev acc
    | node :: tail ->
        if can_open_proof node then scan true acc tail
        else if can_close_proof node then scan false acc tail
        else if (not in_proof) && is_ltac node then
          scan false (node :: acc) tail
        else scan in_proof acc tail
  in
  Ok (scan false [] doc.elements)

let split_at_id (target_id : Uuidm.t) (doc : t) :
    (Syntax_node.t list * Syntax_node.t list, Error.t) result =
  match
    List_utils.split_around (fun x -> Uuidm.equal x.id target_id) doc.elements
  with
  | Some (left, _, right) -> Ok (left, right)
  | None ->
      Error.format_to_or_error
        "Error: target with id %S not found in the document"
        (Uuidm.to_string target_id)

let split_around_id (target_id : Uuidm.t) (node_list : Syntax_node.t list) :
    (Syntax_node.t list * Syntax_node.t * Syntax_node.t list) option =
  List_utils.split_around (fun x -> Uuidm.equal x.id target_id) node_list

let sections_of_node (doc : t) (node : Syntax_node.t) :
    (Names.Id.t list, Error.t) result =
  let rec aux sec_acc (nodes : Syntax_node.t list) =
    match nodes with
    | [] -> sec_acc
    | n :: rest -> (
        match Syntax_node.synterp_expr n with
        | Some (VernacBeginSection ident) -> aux (ident.v :: sec_acc) rest
        | Some (VernacEndSegment ident) -> (
            match sec_acc with
            | cur_sec :: outer when Names.Id.equal cur_sec ident.v ->
                aux outer rest
            | _ -> aux sec_acc rest)
        | _ -> aux sec_acc rest)
  in
  let* before, _ = split_at_id node.id doc in
  Ok (aux [] before)

let get_section_nodes (doc : t) (section_name : string) :
    (Syntax_node.t * Syntax_node.t) option =
  let section_open =
    List.find_opt
      (fun node ->
        match Syntax_node.synterp_expr node with
        | Some (VernacBeginSection ident)
          when String.equal (Names.Id.to_string ident.v) section_name ->
            true
        | _ -> false)
      doc.elements
  in
  let section_end =
    List.find_opt
      (fun node ->
        match Syntax_node.synterp_expr node with
        | Some (VernacEndSegment ident)
          when String.equal (Names.Id.to_string ident.v) section_name ->
            true
        | _ -> false)
      doc.elements
  in
  Option_utils.pair section_open section_end

let get_node_section_close (doc : t) (node : Syntax_node.t) :
    (Syntax_node.t, Error.t) result =
  let* node_sections = sections_of_node doc node in
  let node_inner_section = node_sections |> List_utils.head_opt in
  let section_close_opt =
    Option.map
      (fun (inner_section : Names.variable) ->
        let inner_section_str = Names.Id.to_string inner_section in
        Option.map snd (get_section_nodes doc inner_section_str))
      node_inner_section
    |> Option.flatten
  in
  match section_close_opt with
  | Some section_close -> Ok section_close
  | None ->
      List_utils.last doc.elements
      |> Option_utils.to_result
           ~none:(Error.string_to_or_error "Got an empty document as input")

let shift_block_checked ~(line : int) ~(char : int)
    ?(pred : Syntax_node.t -> bool = fun _ -> true) (nodes : Syntax_node.t list)
    : (Syntax_node.t list, Error.t) result =
  let min_char =
    List.fold_left
      (fun acc n ->
        if pred n then
          let node_min = min n.range.start.character n.range.end_.character in
          Some
            (match acc with
            | None -> node_min
            | Some current_min -> min current_min node_min)
        else acc)
      None nodes
  in
  match min_char with
  | None -> Ok nodes
  | Some min_char ->
      if min_char + char < 0 then
        Error.format_to_or_error
          "Shift would create negative character positions (min_char=%d \
           shift=%d)"
          min_char char
      else
        List_utils.map_result
          (fun node ->
            if pred node then Syntax_node.move_by ~lines:line ~chars:char node
            else Ok node)
          nodes

let with_elements (elements : Syntax_node.t list) (doc : t) :
    (t, Error.t) result =
  let* document_repr =
    dump_sorted_elements_to_string
      ~initial_capacity:(String.length doc.document_repr)
      elements
  in
  Ok { doc with elements; document_repr }

let remove_node_from_elements ~(target_id : Uuidm.t)
    ~(remove_method : remove_method) (elements : Syntax_node.t list) :
    (Syntax_node.t list, Error.t) result =
  match split_around_id target_id elements with
  | None ->
      Error.format_to_or_error
        "The element with id: %s wasn't found in the document"
        (Uuidm.to_string target_id)
  | Some (before, removed_node, after) ->
      let* shifted_after =
        match remove_method with
        | LeaveBlank -> Ok after
        | ShiftNode -> (
            match after with
            | [] -> Ok []
            | first_after :: _ ->
                let removed_start = removed_node.range.start in
                if first_after.range.start.line = removed_start.line then
                  (* Same line: close the removed node, but preserve the original separator
                     width that was between removed and first_after. *)
                  let sep =
                    first_after.range.start.character
                    - removed_node.range.end_.character
                  in
                  if sep < 0 then
                    Error.format_to_or_error
                      "remove_node_with_id(ShiftNode): overlap: after starts \
                       before removed ends\n\
                       removed=%s (%s)\n\
                       after=%s (%s)"
                      (Syntax_node.repr removed_node)
                      (Code_range.to_string removed_node.range)
                      (Syntax_node.repr first_after)
                      (Code_range.to_string first_after.range)
                  else
                    let desired_start_char = removed_start.character + sep in
                    let dc =
                      desired_start_char - first_after.range.start.character
                    in
                    if dc = 0 then Ok after
                    else
                      List_utils.map_result
                        (fun x ->
                          if x.range.start.line = removed_start.line then
                            Syntax_node.move_by ~lines:0 ~chars:dc x
                          else Ok x)
                        after
                else
                  let dl = removed_start.line - first_after.range.start.line in
                  List_utils.map_result
                    (Syntax_node.move_by ~lines:dl ~chars:0)
                    after)
      in
      Ok (before @ shifted_after)

let remove_node_with_id (target_id : Uuidm.t) ?(remove_method = ShiftNode)
    (doc : t) : (t, Error.t) result =
  let* elements =
    remove_node_from_elements ~target_id ~remove_method doc.elements
  in
  with_elements elements doc

let insert_node (new_node : Syntax_node.t) ?(shift_method = ShiftVertically)
    (doc : t) : (t, Error.t) result =
  let sorted = doc.elements in
  let before, previous, after =
    match shift_method with
    | ShiftVertically ->
        List_utils.split_while_with_last
          (fun node -> node.range.start.line < new_node.range.start.line)
          sorted
    | ShiftHorizontally ->
        List_utils.split_while_with_last
          (fun node ->
            Code_point.compare node.range.start new_node.range.start < 0)
          sorted
  in

  match previous with
  | Some prev when not (Code_point.leq prev.range.end_ new_node.range.start) ->
      Error.format_to_or_error
        "insert_node: new node starts before previous ends\n\
         prev=%s (%s)\n\
         new=%s (%s)"
        (Syntax_node.repr prev)
        (Code_range.to_string prev.range)
        (Syntax_node.repr new_node)
        (Code_range.to_string new_node.range)
  | Some _ | None -> (
      match shift_method with
      | ShiftHorizontally ->
          (* Horizontal insert must be single-line *)
          if new_node.range.start.line <> new_node.range.end_.line then
            Error.format_to_or_error
              "insert_node: ShiftHorizontally requires a single-line node, got \
               %s"
              (Code_range.to_string new_node.range)
          else
            let line = new_node.range.start.line in
            let insert_at = new_node.range.start.character in
            let inserted_width =
              new_node.range.end_.character - new_node.range.start.character
            in
            let extra_sep =
              match after with
              | first_after :: _ ->
                  if
                    first_after.range.start.line = line
                    && first_after.range.start.character = insert_at
                  then 1
                  else 0
              | [] -> 0
            in
            let total_shift = inserted_width + extra_sep in
            let* new_after =
              if total_shift = 0 then Ok after
              else
                List_utils.map_result
                  (fun x ->
                    if
                      x.range.start.line = line
                      && x.range.start.character >= insert_at
                    then Syntax_node.move_by ~lines:0 ~chars:total_shift x
                    else Ok x)
                  after
            in
            let elements = before @ (new_node :: new_after) in
            with_elements elements doc
      | ShiftVertically ->
          (* Push down only if we overlap the next node; and push by number of
           newlines inserted, not "height in lines". *)
          let needs_push =
            match after with
            | [] -> false
            | first_after :: _ ->
                not (Code_point.leq new_node.range.end_ first_after.range.start)
          in
          let* new_after =
            if not needs_push then Ok after
            else
              let delta_lines =
                new_node.range.end_.line - new_node.range.start.line
              in
              (* For vertical inserts, treat the node as occupying full lines. *)
              let push_lines = delta_lines + 1 in
              shift_block_checked ~line:push_lines ~char:0 after
          in
          let elements = before @ (new_node :: new_after) in
          with_elements elements doc)

let replace_node (target_id : Uuidm.t) (replacement : Syntax_node.t) (doc : t) :
    (t, Error.t) result =
  match split_around_id target_id doc.elements with
  | None ->
      Error.format_to_or_error "The target node with id: %s doesn't exist"
        (Uuidm.to_string target_id)
  | Some (before, target, after) ->
      let replacement = Syntax_node.move_to target.range.start replacement in

      let is_single_line =
        replacement.range.start.line = replacement.range.end_.line
      in

      let target_is_multiline =
        target.range.start.line <> target.range.end_.line
      in
      if target_is_multiline || not is_single_line then
        let delta_lines =
          replacement.range.end_.line - target.range.end_.line
        in
        let end_char_delta =
          replacement.range.end_.character - target.range.end_.character
        in

        let* shifted_after =
          List_utils.map_result
            (fun node ->
              if node.range.start.line = target.range.end_.line then
                Syntax_node.move_by ~lines:delta_lines ~chars:end_char_delta
                  node
              else if node.range.start.line > target.range.end_.line then
                Syntax_node.move_by ~lines:delta_lines ~chars:0 node
              else Ok node)
            after
        in
        let elements = before @ (replacement :: shifted_after) in
        with_elements elements doc
      else
        let old_width =
          target.range.end_.character - target.range.start.character
        in
        let new_width =
          replacement.range.end_.character - replacement.range.start.character
        in
        let delta = new_width - old_width in

        let line = replacement.range.start.line in
        let insert_at = replacement.range.start.character in
        let predicate x =
          x.range.start.line = line && x.range.start.character >= insert_at
        in

        let* shifted_after =
          if delta = 0 then Ok after
          else shift_block_checked ~line:0 ~char:delta ~pred:predicate after
        in
        let elements = before @ (replacement :: shifted_after) in
        with_elements elements doc

let apply_transformation_step (step : Transforming_step.t) (doc : t) :
    (t, Error.t) result =
  match step with
  | Remove id -> remove_node_with_id id doc
  | Replace (id, new_node) -> replace_node id new_node doc
  | Add new_node -> insert_node new_node doc
  | Attach (attached_node, attach_position, anchor_id) -> (
      match element_with_id_opt anchor_id doc with
      | None ->
          Error.format_to_or_error
            "Can't find the node with id: %s to attach (%s) to"
            (Uuidm.to_string anchor_id)
            (repr attached_node)
      | Some target -> (
          let* attached_node_start_point =
            match attach_position with
            | LineBefore -> Ok target.range.start
            (* we don't shift back as by default, equal elements are pushed after *)
            | LineAfter ->
                Code_point.make
                  ~line:(target.range.end_.line + 1)
                  ~character:target.range.start.character
            | SameLine -> Code_point.shift ~lines:0 ~chars:1 target.range.end_
          in

          let new_node =
            Syntax_node.move_to attached_node_start_point attached_node
          in

          match attach_position with
          | SameLine -> insert_node ~shift_method:ShiftHorizontally new_node doc
          | LineAfter | LineBefore ->
              insert_node ~shift_method:ShiftVertically new_node doc))

let apply_transformations_steps (steps : Transforming_step.t list) (doc : t) :
    (t, Error.t) result =
  List_utils.fold_left_result
    (fun (doc : t) step -> apply_transformation_step step doc)
    doc steps
