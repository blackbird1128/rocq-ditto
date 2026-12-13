open Fleche

type test = {
  filename : string;
  description : string;
  run : Doc.t -> unit -> unit;
}

let test (filename : string) (description : string)
    (run : Doc.t -> unit -> unit) : test =
  { filename; description; run }
