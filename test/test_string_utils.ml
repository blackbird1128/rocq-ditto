open Alcotest
open Ditto.String_utils
open Ditto_test_support.Test_support
open Ditto

let test_split_prefix_simple () =
  check
    (option (pair string string))
    "Splitting a simple prefix should return that prefix and the rest of the \
     string"
    (Some ("hello", "world"))
    (split_prefix ~prefix:"hello" "helloworld")

let test_splitting_prefix_is_string () =
  check
    (option (pair string string))
    "Spltting by prefix when the prefix is the whole string should return that \
     string and an empty string"
    (Some ("helloworld", ""))
    (split_prefix ~prefix:"helloworld" "helloworld")

let test_splitting_unexisting_prefix () =
  check
    (option (pair string string))
    "Splitting by prefix when the prefix isn't in the string should returns \
     None"
    None
    (split_prefix ~prefix:"zebra" "hello world")

let test_splitting_empty_prefix () =
  check
    (option (pair string string))
    "Splitting by prefix when the prefix is an empty string should return an \
     empty string and the string"
    (Some ("", "hello world"))
    (split_prefix ~prefix:"" "hello world")

let test_splitting_prefix_longer_than_container () =
  check
    (option (pair string string))
    "Splitting by prefix when the prefix is longer than the string should \
     return None"
    None
    (split_prefix ~prefix:"hello" "hell")

let test_remove_prefix_simple () =
  check string
    "Removing a simple prefix from a string should return that string without \
     the prefix"
    "world"
    (remove_prefix "helloworld" ~prefix:"hello")

let test_remove_prefix_prefix_is_whole_string () =
  check string
    "Removing a prefix when the prefix is the entire string should return an \
     empty string"
    ""
    (remove_prefix "helloworld" ~prefix:"helloworld")

let test_remove_prefix_not_existing_prefix () =
  check string "Removing a non-existing prefix should leave the string intact"
    "hello world"
    (remove_prefix "hello world" ~prefix:"zebra")

let test_remove_prefix_empty_prefix () =
  check string "Removing an empty prefix should leave the string intact"
    "hello world"
    (remove_prefix "hello world" ~prefix:"")

let test_remove_prefix_longer_than_container () =
  check string
    "Remove a prefix longer than the string should leave the string intact"
    "helloworld"
    (remove_prefix "helloworld" ~prefix:"helloworldworldworld")

let test_remove_suffix_simple () =
  check string
    "Removing a simple suffix from a string should return that string without \
     the suffix"
    "hello"
    (remove_suffix "helloworld" ~suffix:"world")

let test_remove_suffix_suffix_is_whole_string () =
  check string
    "Removing a suffix when the suffix is the entire string should return an \
     empty string"
    ""
    (remove_suffix "helloworld" ~suffix:"helloworld")

let test_remove_suffix_not_existing_suffix () =
  check string "Removing a non-existing suffix should leave the string intact"
    "hello world"
    (remove_suffix "hello world" ~suffix:"zebra")

let test_remove_suffix_empty_suffix () =
  check string "Removing an empty suffix should leave the string intact"
    "hello world"
    (remove_suffix "hello world" ~suffix:"")

let test_remove_suffix_longer_than_container () =
  check string
    "Remove a suffix longer than the string should leave the string intact"
    "helloworld"
    (remove_suffix "helloworld" ~suffix:"worldworldhelloworld")

let test_simple_contains () =
  check bool "\"hello world\" should contains \"world\"" true
    (contains ~substring:"world" "hello world")

let test_simple_not_contains () =
  check bool "\"hello world\" should not contains \"zebra\"" false
    (contains ~substring:"zebra" "hello world")

let test_not_contains_substring_longer_than_container () =
  check bool "\"hello world\" should not contains \"hello world from tests\""
    false
    (contains ~substring:"hello world from tests" "hello world")

let test_empty_string_contains_no_nonempty_subtring =
  QCheck.Test.make ~count:1000
    ~name:"An empty string should not contain a non empty substring"
    QCheck.(string_size (Gen.int_range 1 100000))
    (fun s -> not (contains ~substring:s ""))

let test_empty_substring_contained_in_all_strings_prop =
  QCheck.Test.make ~count:1000
    ~name:"The empty string is a substring of every string"
    QCheck.(string)
    (fun s -> contains ~substring:"" s)

let test_split_words_simple () =
  check (list string) "Each word should be split correctly at the space"
    [ "hello"; "world" ]
    (split_words "hello world")

let test_split_words_empty () =
  check (list string) "An empty string should return no words" []
    (split_words "")

let test_split_words_multiple_spaces () =
  check (list string) "Each word should be split correctly, normalizing spaces"
    [ "hello"; "world" ]
    (split_words "hello   world")

let test_split_words_tab () =
  check (list string) "Each word should be split correctly at the tab"
    [ "hello"; "world" ]
    (split_words "hello\tworld")

let test_split_words_trimming () =
  check (list string) "Each word should be trimmed correctly at both ends"
    [ "hello"; "world" ]
    (split_words "  hello  world  ")

let test_split_words_newline () =
  check (list string) "Each word should be split at the newline"
    [ "hello"; "world" ]
    (split_words "hello \n world")

let test_split_words_crlf () =
  check (list string) "Each word should be split at the CRLF"
    [ "hello"; "world" ]
    (split_words "hello \r\n world")

let test_split_words_line_break separator () =
  check (list string) "A line break alone separates two words"
    [ "hello"; "world" ]
    (split_words ("hello" ^ separator ^ "world"))

let test_split_words_only_line_breaks () =
  check (list string) "Line breaks alone produce no words" []
    (split_words "\n\r\n")

let test_split_at_simple () =
  check
    (result (pair string string) error_testable)
    "The words should be split at ','"
    (Ok ("hello", "world"))
    (split_at ',' "hello,world")

let test_split_at_empty () =
  check
    (result (pair string string) error_testable)
    "split_at on an empty string should return an error"
    (Error.string_to_or_error "Couldn't find the split point ',' in \"\"")
    (split_at ',' "")

let test_split_at_first () =
  check
    (result (pair string string) error_testable)
    "split_at should split at the first occurrence"
    (Ok ("hello", "world,there"))
    (split_at ',' "hello,world,there")

let test_split_at_no_separator () =
  check
    (result (pair string string) error_testable)
    "split_at should fail when the separator is absent"
    (Error.format_to_or_error "Couldn't find the split point %C in %S" ','
       "helloworld")
    (split_at ',' "helloworld")

let test_split_at_first_char () =
  check
    (result (pair string string) error_testable)
    "split_at should return an empty string and the rest of the string when \
     the separator is the first char"
    (Ok ("", "hey there"))
    (split_at ',' ",hey there")

let test_split_at_last_char () =
  check
    (result (pair string string) error_testable)
    "split_at should return the first part of the string and an empty string \
     when the separator is the last char"
    (Ok ("hey there", ""))
    (split_at ',' "hey there,")

let test_cut_is_equivalent_to_split_at_for_len_one =
  QCheck.Test.make ~count:1000
    ~name:
      "cut is equivalent to split at for a string of length one on succes or \
       both fail"
    QCheck.(pair char string)
    (fun (cut_or_split, to_split) ->
      match
        ( cut (String.make 1 cut_or_split) to_split,
          split_at cut_or_split to_split )
      with
      | ( Ok (first_part_cut, second_part_cut),
          Ok (first_part_split_at, second_part_split_at) ) ->
          String.equal first_part_cut first_part_split_at
          && String.equal second_part_cut second_part_split_at
      | Error _, Error _ -> true
      | _ -> false)

let test_cut_simple () =
  check
    (result (pair string string) error_testable)
    "the string should be cut at -<8-"
    (Ok ("cut", "here"))
    (cut "->8-" "cut->8-here")

let test_cut_empty_string () =
  check
    (result (pair string string) error_testable)
    "an empty string should not be cut"
    (Error.format_to_or_error "Couldn't find the cut point \"->8-\" in \"\"")
    (cut "->8-" "")

let test_cut_no_cut_point () =
  check
    (result (pair string string) error_testable)
    "cut should fail when the cut string isn't in the container"
    (Error.format_to_or_error "Couldn't find the cut point %S in %S" "--"
       "helloworld")
    (cut "--" "helloworld")

let test_cut_first_occurence () =
  check
    (result (pair string string) error_testable)
    "cut should cut at the first occurrence"
    (Ok ("cut", "here--not--here"))
    (cut "--" "cut--here--not--here")

let test_cut_prefix () =
  check
    (result (pair string string) error_testable)
    "cut on a prefix should return an empty string and the rest of the string"
    (Ok ("", "world"))
    (cut "prefix" "prefixworld")

let test_cut_suffix () =
  check
    (result (pair string string) error_testable)
    "cut on a suffix should return the first part of the string and an empty \
     string"
    (Ok ("world", ""))
    (cut "suffix" "worldsuffix")

let test_split_by_newline_simple () =
  let to_split = "line one\nline two" in
  check (list string) "" [ "line one"; "line two" ] (split_by_newline to_split)

let test_split_by_newline_without_newlines_prop =
  QCheck.Test.make ~count:1000
    ~name:
      "splitting by newline a string without newlines should return the \
       original string"
    QCheck.(string_of Gen.char)
    (fun s ->
      QCheck.assume (String.contains s '\n' = false);
      match split_by_newline s with [ res ] -> String.equal s res | _ -> false)

let test_split_by_newline_reconstruct_unix_newlines_prop =
  QCheck.Test.make ~count:1000
    ~name:
      "splitting by newline a string with no '\\r' should have a String.concat \
       inverse"
    QCheck.(string_of Gen.char)
    (fun s ->
      QCheck.assume (String.contains s '\r' = false);
      String.equal (String.concat "\n" (split_by_newline s)) s)

let () =
  let qcheck_tests =
    List.map QCheck_alcotest.to_alcotest
      [
        test_empty_string_contains_no_nonempty_subtring;
        test_empty_substring_contained_in_all_strings_prop;
        test_cut_is_equivalent_to_split_at_for_len_one;
        test_split_by_newline_without_newlines_prop;
        test_split_by_newline_reconstruct_unix_newlines_prop;
      ]
  in

  run "String utils"
    [
      ("Property tests", qcheck_tests);
      ( "String utils tests",
        [
          test_case "test splitting a simple prefix from a string" `Quick
            test_split_prefix_simple;
          test_case "test splitting a prefix when it is the entire string"
            `Quick test_splitting_prefix_is_string;
          test_case "test splitting by an unexisting prefix" `Quick
            test_splitting_unexisting_prefix;
          test_case "test splitting by an empty prefix" `Quick
            test_splitting_empty_prefix;
          test_case "test splitting by a prefix longer than the string" `Quick
            test_splitting_prefix_longer_than_container;
          test_case "test removing a simple prefix" `Quick
            test_remove_prefix_simple;
          test_case "test removing a prefix when it is the entire string" `Quick
            test_remove_prefix_prefix_is_whole_string;
          test_case "test removing a non-existing prefix" `Quick
            test_remove_prefix_not_existing_prefix;
          test_case "test removing an empty prefix" `Quick
            test_remove_prefix_empty_prefix;
          test_case "test removing a prefix longer than the string" `Quick
            test_remove_prefix_longer_than_container;
          test_case "test removing a simple suffix" `Quick
            test_remove_suffix_simple;
          test_case "test removing a suffix when it is the entire string" `Quick
            test_remove_suffix_suffix_is_whole_string;
          test_case "test removing a non-existing suffix" `Quick
            test_remove_suffix_not_existing_suffix;
          test_case "test removing an empty suffix" `Quick
            test_remove_suffix_empty_suffix;
          test_case "test removing a suffix longer than the string" `Quick
            test_remove_suffix_longer_than_container;
          test_case "test a simple string containing a simple substring" `Quick
            test_simple_contains;
          test_case
            "test a simple string doesn't contains an unrelated substring"
            `Quick test_simple_not_contains;
          test_case "test that a string doesn't contains a longer substring"
            `Quick test_not_contains_substring_longer_than_container;
          test_case "test splitting a simple string of two words" `Quick
            test_split_words_simple;
          test_case "test splitting words in an empty string" `Quick
            test_split_words_empty;
          test_case "test splitting words separated by multiple spaces" `Quick
            test_split_words_multiple_spaces;
          test_case "test splitting words separated by a tab" `Quick
            test_split_words_tab;
          test_case "test splitting words correctly trim" `Quick
            test_split_words_trimming;
          test_case "test splitting words around a newline" `Quick
            test_split_words_newline;
          test_case "test splitting words around CRLF" `Quick
            test_split_words_crlf;
          test_case "split words separated by LF alone" `Quick
            (test_split_words_line_break "\n");
          test_case "split words separated by CRLF alone" `Quick
            (test_split_words_line_break "\r\n");
          test_case "split words separated by CR alone" `Quick
            (test_split_words_line_break "\r");
          test_case "split a string containing only line breaks" `Quick
            test_split_words_only_line_breaks;
          test_case "test splitting at char simple string" `Quick
            test_split_at_simple;
          test_case "test splitting at char empty string" `Quick
            test_split_at_empty;
          test_case "test splitting at char with separator absent" `Quick
            test_split_at_no_separator;
          test_case "test splitting at char, multiple separators" `Quick
            test_split_at_first;
          test_case "test splitting at char on the first char" `Quick
            test_split_at_first_char;
          test_case "test splitting at char on the last char" `Quick
            test_split_at_last_char;
          test_case "test cutting at string simple string" `Quick
            test_cut_simple;
          test_case "test cutting a string with no cut point" `Quick
            test_cut_no_cut_point;
          test_case "test cutting at string empty string" `Quick
            test_cut_empty_string;
          test_case "test cutting the first occurrence" `Quick
            test_cut_first_occurence;
          test_case "test cutting at the prefix of a string" `Quick
            test_cut_prefix;
          test_case "test cutting at the suffix of a string" `Quick
            test_cut_suffix;
          test_case "test splitting by newline a simple string" `Quick
            test_split_by_newline_simple;
        ] );
    ]
