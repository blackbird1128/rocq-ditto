open Fleche
open Ditto
open Ditto.Proof
open Ditto_cli_lib
open Ditto_cli_lib.Plugin_configuration

let pp_list pp fmt xs =
  Format.fprintf fmt "@[<hov>[%a]@]"
    (Format.pp_print_list ~pp_sep:(fun fmt () -> Format.fprintf fmt ";@ ") pp)
    xs

let to_string pp x = Format.asprintf "%a" pp x
let list_to_json to_json xs : Yojson.Safe.t = `List (List.map to_json xs)

type scoped_function =
  | ProofScope of
      (Rocq_document.t -> Proof.t -> (Transforming_step.t list, Error.t) result)
  | DocScope of (Rocq_document.t -> (Transforming_step.t list, Error.t) result)

let print_induction_count (formatter : Format.formatter) (count : int) =
  Format.fprintf formatter "induction count: %s" (string_of_int count)

let induction_count_to_json (count : int) : Yojson.Safe.t =
  `Assoc [ ("count", `Int count) ]

let statistic_kind_to_statistic (kind : statistic_kind) : Statistics.packed =
  match kind with
  | CountInduction ->
      Statistics.Statistic
        {
          name = "count induction";
          scope = DocScope Statistics.count_induction;
          empty = 0;
          combine = ( + );
          pp = print_induction_count;
          to_json = induction_count_to_json;
        }
  | CountProofStatus ->
      Statistics.Statistic
        {
          name = "count proof status";
          scope = DocScope Statistics.count_proof_status;
          empty = { proved = 0; admitted = 0 };
          combine = Statistics.add_proof_status_count;
          pp = Statistics.pp_proof_status_count;
          to_json = Statistics.proof_status_count_to_json;
        }
  | ListLemmaNames ->
      Statistics.Statistic
        {
          name = "list proof names";
          scope = DocScope Statistics.get_lemma_names;
          empty = [];
          combine = List.append;
          pp = pp_list Format.pp_print_string;
          to_json = list_to_json (fun name -> `String name);
        }
  | ListStableLemmas ->
      Statistics.Statistic
        {
          name = "list stable lemmas names";
          scope = DocScope Statistics.get_stable_lemma_names;
          empty = [];
          combine = List.append;
          pp = pp_list Format.pp_print_string;
          to_json = list_to_json (fun name -> `String name);
        }
  | ListLemmaAndAxioms ->
      Statistics.Statistic
        {
          name = "list each lemma and their axiom";
          scope = DocScope Statistics.get_lemma_and_assoc_axioms;
          empty = [];
          combine = List.append;
          pp = pp_list Statistics.pp_lemma;
          to_json = list_to_json Statistics.lemma_to_json;
        }
  | ListLemmaAndDependencies ->
      Statistics.Statistic
        {
          name = "list each lemma and their direct dependencies";
          scope = DocScope Statistics.get_lemma_and_assoc_dependencies;
          empty = [];
          combine = List.append;
          pp = pp_list Statistics.pp_proof_dependencies;
          to_json = list_to_json Statistics.proof_dependencies_to_json;
        }
  | ListLemmaAndRequirements ->
      Statistics.Statistic
        {
          name = "list each lemma and their in file dependencies";
          scope = DocScope Statistics.get_lemma_requirement_in_file;
          empty = [];
          combine = List.append;
          pp = pp_list Statistics.pp_proof_requirements;
          to_json = list_to_json Statistics.proof_requirements_to_json;
        }
  | GetProofTerms ->
      Statistics.Statistic
        {
          name = "extract each proof term";
          scope = DocScope Statistics.get_proof_terms;
          empty = [];
          combine = List.append;
          pp = pp_list Statistics.pp_printed_proof_term;
          to_json = list_to_json Statistics.printed_proof_term_to_json;
        }

let wrap_to_treeify (doc : Rocq_document.t) (x : Proof.t) :
    (Syntax_node.t Nary_tree.t, Error.t) result =
  Proof_tree.treeify_proof doc x

let transformation_kind_to_scoped_function (kind : transformation_kind) :
    scoped_function =
  let ( let* ) = Result.bind in
  match kind with
  | RenameDefinition -> DocScope Transformations.rename_definition
  | ExplicitFreshVariables ->
      ProofScope Transformations.explicit_fresh_variables
  | TurnIntoOneliner ->
      ProofScope
        (fun doc x ->
          let* proof_tree = wrap_to_treeify doc x in
          Transformations.turn_into_oneliner doc proof_tree)
  | ReplaceAutoWithSteps -> ProofScope Transformations.replace_auto_with_steps
  | CompressIntro -> ProofScope Transformations.compress_intro
  | FlattenGoalSelectors -> ProofScope Transformations.flatten_goal_selectors
  | ExplicitIdentInIntro -> ProofScope Transformations.name_identifier_in_intro
  | ExplicitApply -> ProofScope Transformations.explicit_apply
  | EliminateApplyWith -> ProofScope Transformations.eliminate_apply_with
  | ReplaceInductionWithDestruct ->
      ProofScope Transformations.replace_induction_by_destruct_when_possible
  | AddProofNodeIfMissing ->
      ProofScope Transformations.add_proof_node_if_missing
  | AddProofNodeIfMissingDoc ->
      DocScope Transformations.add_proof_node_if_missing_doc
  | RemoveProofWith -> ProofScope Transformations.remove_proof_with
  | RemoveProofWithDoc -> DocScope Transformations.remove_proof_with_doc
  | ConstructiviseGeocoq -> DocScope Constructivisation.constructivise_doc
  | ConstructivisationPost ->
      DocScope Constructivisation_post.constructivisation_post
  | RocqToLean -> DocScope Rocq_to_lean.rocq_to_lean
  | IdProofTransformation -> ProofScope Transformations.id_transform
  | IdDocTransformation -> DocScope (fun _ -> Ok [])

let local_apply_doc_transformation (doc_acc : Rocq_document.t)
    (trans : Rocq_document.t -> (Transforming_step.t list, Error.t) result) :
    (Rocq_document.t * Run_summary.t, Error.t) result =
  let ( let* ) = Result.bind in
  let* steps = trans doc_acc in
  let summary : Run_summary.t = Run_summary.of_step_list steps in
  let* new_doc = Rocq_document.apply_transformations_steps steps doc_acc in
  Ok (new_doc, summary)

let print_current_running (proof_count : int) (proof_total : int)
    (proof_name : string) (transformation_kind : transformation_kind)
    (verbosity : verbosity) =
  match verbosity with
  | Verbose ->
      Printf.eprintf "Running transformation %s on %-20s (%d/%d)%!\n%!"
        (transformation_kind_to_string transformation_kind)
        proof_name (proof_count + 1) proof_total
  | Normal ->
      Printf.eprintf "\027[2K\rRunning transformation %s on %-20s(%d/%d)%!"
        (transformation_kind_to_string transformation_kind)
        proof_name (proof_count + 1) proof_total
  | Quiet -> ()

type summarized_document = { doc : Rocq_document.t; summary : Run_summary.t }

let apply_steps
    (transformation_steps : (Transforming_step.t list, Error.t) result)
    (curr_state : summarized_document) (proof_count : int) (proof : Proof.t) :
    (summarized_document, Error.t) result
    * int
    * summarized_document
    * Proof.t option =
  match transformation_steps with
  | Ok steps ->
      let result =
        Rocq_document.apply_transformations_steps steps curr_state.doc
        |> Result.map (fun doc ->
            {
              doc;
              summary =
                Run_summary.add curr_state.summary
                  (Run_summary.of_step_list steps);
            })
      in
      (result, proof_count + 1, curr_state, Some proof)
  | Error err -> (Error err, proof_count, curr_state, Some proof)

let display_transformation_error (prev_proof : Proof.t option)
    (transformation_kind : transformation_kind) (err : Error.t) =
  let prev_proof_name =
    match prev_proof with
    | Some prev_proof ->
        Option.default "anonymous"
          (Proof.get_proof_name prev_proof |> Option.map Names.Id.to_string)
    | None -> "None"
  in
  let transformation_name = transformation_kind_to_string transformation_kind in

  Printf.eprintf
    "Error when running the transformation %s on %s, canceling it\nError: %s%!"
    transformation_name prev_proof_name (Error.to_string_hum err)

let local_apply_proof_transformation (doc_acc : Rocq_document.t)
    (transformation :
      Rocq_document.t -> Proof.t -> (Transforming_step.t list, Error.t) result)
    (transformation_kind : transformation_kind) (proof_list : Proof.t list)
    (verbosity : verbosity) : Rocq_document.t * Run_summary.t =
  let proof_total = List.length proof_list in
  let first_proof = List_utils.head_opt proof_list in
  let token = Coq.Limits.Token.create () in
  let empty_summary = Run_summary.empty in
  let initial_state = { doc = doc_acc; summary = empty_summary } in

  let res, _, _, prev_proof =
    List.fold_left
      (fun (doc_acc_bis, proof_count, prev_state, (prev_proof : Proof.t option))
           proof ->
        let curr_state =
          match doc_acc_bis with
          | Ok curr_state -> curr_state
          | Error err ->
              display_transformation_error prev_proof transformation_kind err;
              prev_state
        in

        let status_before =
          Runner.get_state_before curr_state.doc proof.opening token
        in
        let proof_name =
          Option.default "anonymous"
            (Proof.get_proof_name proof |> Option.map Names.Id.to_string)
        in
        print_current_running proof_count proof_total proof_name
          transformation_kind verbosity;
        Printf.eprintf "\n%!";
        let selected_state =
          match status_before with
          | Ok _ -> curr_state
          | Error _ ->
              let prev_proof_name =
                Option.map
                  (fun p ->
                    Proof.get_proof_name p |> Option.map Names.Id.to_string)
                  prev_proof
                |> Option.flatten
                |> Option.default "No previous proof ? This might be a bug\n"
              in
              Printf.eprintf
                "Invalid state after transforming proof %s, canceling it \n"
                prev_proof_name;
              prev_state
        in
        let transformation_steps = transformation selected_state.doc proof in
        apply_steps transformation_steps selected_state proof_count proof)
      (Ok initial_state, 0, initial_state, first_proof)
      proof_list
  in
  match res with
  | Ok { doc; summary } -> (doc, summary)
  | Error err ->
      display_transformation_error prev_proof transformation_kind err;
      (doc_acc, empty_summary)

let print_info (filename : string) (verbosity : verbosity) : unit =
  Printf.eprintf "\nAll transformations applied, writing to file %s\n%!"
    filename;

  match verbosity with
  | Verbose ->
      let stats = Stats.Global.dump () in
      Printf.eprintf "rocq-ditto stats: %s\n" (Stats.Global.to_string stats);
      Printf.eprintf "rocq-ditto %s\n" (Memo.GlobalCacheStats.stats ())
  | _ -> ()

let statistic_action (doc : Fleche.Doc.t) (config : statistic_configuration) =
  let ( let* ) = Result.bind in

  let* parsed_doc = Rocq_document.parse_document doc in

  if config.format = Text then
    Printf.eprintf "applying statistic : %s\n"
      (statistic_kind_to_string config.statistic_kind);

  let (Statistics.Statistic stat) =
    statistic_kind_to_statistic config.statistic_kind
  in
  let* value = Statistics.run parsed_doc stat in
  (match config.format with
  | Text -> Format.printf "%a@." stat.pp value
  | Json ->
      Format.printf "%a@."
        (Yojson.Safe.pretty_print ~std:false)
        (stat.to_json value));
  Ok ()

let save_vo_to_file (filename : string) (doc : Rocq_document.t)
    (doc_uri : Lang.LUri.File.t) (token : Coq.Limits.Token.t) :
    (unit, Error.t) result =
  let ( let* ) = Result.bind in
  Printf.eprintf "Saving vo: ";
  let* uri =
    Lang.LUri.of_string filename
    |> Lang.LUri.File.of_uri
    |> Result.map_error Error.of_string
  in

  let ldir = Coq.Workspace.dirpath_of_uri ~uri:doc_uri in
  let in_file = Lang.LUri.File.to_string_file uri in
  let* state = Runner.run_nodes doc.root_state token doc.elements in

  let res =
    Coq.Save.save_vo ~token ~st:state ~ldir ~in_file |> Error.protect_to_result
  in
  Result.iter (fun _ -> Printf.eprintf "vo saved successfully\n") res;
  res

let transformation_action (doc : Fleche.Doc.t) ~(token : Coq.Limits.Token.t)
    (config : transformation_configuration) : (unit, Error.t) result =
  let ( let* ) = Result.bind in

  let uri_str = Lang.LUri.File.to_string_uri doc.uri in

  let _ =
    match config.verbosity with
    | Verbose -> Logs.set_level (Some Logs.Debug)
    | Normal | Quiet -> Logs.set_level (Some Logs.Info)
  in

  let _ =
    match config.progress with
    | Some { current_file_count; total_file_count } ->
        Printf.eprintf
          "Running rocq-ditto on %s (file %d/%d in the project) \n%!" uri_str
          current_file_count total_file_count
    | None -> Printf.eprintf "running rocq-ditto on %s\n%!" uri_str
  in

  let* parsed_document = Rocq_document.parse_document doc in
  let scoped_transformations : (transformation_kind * scoped_function) list =
    List.map
      (fun x -> (x, transformation_kind_to_scoped_function x))
      config.transformation_steps
  in

  let* res =
    List.fold_left
      (fun (doc_acc : (Rocq_document.t, Error.t) result)
           (transformation_kind, transformation) ->
        match (doc_acc, (transformation : scoped_function)) with
        | Ok doc_acc, scoped_trans -> (
            match scoped_trans with
            | ProofScope trans ->
                Printf.eprintf "applying transformation : %s\n"
                  (transformation_kind_to_string transformation_kind);

                let* proof_list =
                  if config.reverse_order then
                    Result.map List.rev (Rocq_document.get_proofs doc_acc)
                  else Rocq_document.get_proofs doc_acc
                in

                let doc, summary =
                  local_apply_proof_transformation doc_acc trans
                    transformation_kind proof_list config.verbosity
                in
                if config.summary then
                  Printf.eprintf "%s\n" (Run_summary.to_string summary);
                Ok doc
            | DocScope trans ->
                let* doc, summary =
                  local_apply_doc_transformation doc_acc trans
                in
                if config.summary then
                  Printf.eprintf "%s\n" (Run_summary.to_string summary);
                Ok doc)
        | Error err, _ -> Error err)
      (Ok parsed_document) scoped_transformations
  in

  print_info config.output_filename config.verbosity;
  let* doc_repr = Rocq_document.dump_to_string res in
  Filesystem.write_file config.output_filename doc_repr;
  if config.save_vo then
    save_vo_to_file config.output_filename res doc.uri token
  else Ok ()

let ditto_plugin ~io:_ ~(token : Coq.Limits.Token.t) ~(doc : Doc.t) :
    (unit, Error.t) result =
  let ( let* ) = Result.bind in
  let out = Format.err_formatter in
  let reporter =
    Logs_fmt.reporter ~pp_header:Cli.pp_header_no_app ~app:out ~dst:out ()
  in
  Logs.set_reporter reporter;

  Printexc.record_backtrace true;

  let diags = List.concat_map (fun (x : Doc.Node.t) -> x.diags) doc.nodes in
  let errors = List.filter Lang.Diagnostic.is_error diags in

  let max_errors = 5 in
  let limited_errors = List.filteri (fun i _ -> i < max_errors) errors in

  match doc.completed with
  | Doc.Completion.Stopped range_stop ->
      Error.format_to_or_error
        "parsing stopped at %s\n\
         %s\n\
         NOTE: errors after the first might be due to the first error."
        (Lang.Range.to_string range_stop)
        (String.concat "\n"
           (List.map Diagnostic_utils.diagnostic_to_string limited_errors))
  | Doc.Completion.Failed range_failed ->
      Error.format_to_or_error
        "parsing failed at %s\n\
         %s\n\
         NOTE: errors after the first might be due to the first error."
        (Lang.Range.to_string range_failed)
        (String.concat "\n"
           (List.map Diagnostic_utils.diagnostic_to_string limited_errors))
  | Doc.Completion.Yes _ -> (
      if errors <> [] then
        Error.format_to_or_error
          "Document was parsed with errors:\n\
           %s\n\
           NOTE: errors after the first might be due to the first error."
          (String.concat "\n"
             (List.map Diagnostic_utils.diagnostic_to_string limited_errors))
      else
        let* plugin_configuration = of_env (Unix.environment ()) in

        match plugin_configuration with
        | TransformationAction config -> transformation_action doc ~token config
        | StatisticAction config -> statistic_action doc config)

let ditto_plugin_hook ~io ~token ~(doc : Doc.t) : unit =
  match ditto_plugin ~io ~token ~doc with
  | Ok _ -> exit 0
  | Error err ->
      prerr_endline (Error.to_string_hum err);
      exit 1

let main () = Theory.Register.Completed.add ditto_plugin_hook
let () = main ()
