open Fleche

type progress = { completed : int; failures : int }
type test_outcome = Passed | Failed

let progress = ref { completed = 0; failures = 0 }

let total_files =
  match Sys.getenv_opt "DITTO_TEST_COUNT" with
  | None -> 1
  | Some value -> (
      match int_of_string_opt value with
      | Some count when count > 0 -> count
      | _ ->
          invalid_arg
            (Printf.sprintf "DITTO_TEST_COUNT must be positive, got %S" value))

let finish_alcotest_output () =
  Format.fprintf Format.std_formatter "\n%!";
  Format.pp_print_flush Format.err_formatter ();
  flush_all ()

let tests_for_document tests filename doc =
  tests
  |> List.filter_map (fun (t : Test_case.test) ->
      if String.equal t.filename filename then
        Some (Alcotest.test_case t.description `Quick (t.run doc))
      else None)

let run_file_tests (filename : string) file_tests =
  match file_tests with
  | [] ->
      Printf.eprintf "No tests registered for %s\n%!" filename;
      Failed
  | _ -> (
      try
        Alcotest.run ~and_exit:false ~bail:false ~compact:false
          ~argv:[| "ignored"; "--color=auto" |]
          ("document tests: " ^ filename)
          [ ("document tests", file_tests) ];
        finish_alcotest_output ();
        Passed
      with Alcotest.Test_error ->
        finish_alcotest_output ();
        Failed)

let advance outcome state =
  {
    completed = state.completed + 1;
    failures = (state.failures + match outcome with Passed -> 0 | Failed -> 1);
  }

let record_outcome outcome =
  let next = advance outcome !progress in
  progress := next;
  if next.completed = total_files then exit (if next.failures = 0 then 0 else 1)
  else if next.completed > total_files then
    failwith "Received more documents than DITTO_TEST_COUNT"

let test_runner tests ~io:_ ~token:_ ~(doc : Doc.t) =
  let filename = Lang.LUri.File.to_string_uri doc.uri |> Filename.basename in
  tests_for_document tests filename doc
  |> run_file_tests filename |> record_outcome

let register tests = Theory.Register.Completed.add (test_runner tests)
