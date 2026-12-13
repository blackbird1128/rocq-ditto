open Fleche

type test = {
  filename : string;
  description : string;
  run : Doc.t -> unit -> unit;
}

val test : string -> string -> (Doc.t -> unit -> unit) -> test
