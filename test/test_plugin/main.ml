let tests =
  List.concat
    [
      Parsing_tests.tests;
      Proof_tests.tests;
      Syntax_node_tests.tests;
      Document_edit_tests.tests;
      Proof_tree_tests.tests;
      Transformation_tests.tests;
      Rename_tests.tests;
    ]

let main () = Test_runner.register tests
let () = main ()
