open Ditto

type transformation_kind =
  | RenameDefinition
  | ExplicitFreshVariables
  | TurnIntoOneliner
  | ReplaceAutoWithSteps
  | FlattenGoalSelectors
  | CompressIntro
  | ReplaceInductionWithDestruct
  | ExplicitIdentInIntro
  | ExplicitApply
  | EliminateApplyWith
  | AddProofNodeIfMissing
  | AddProofNodeIfMissingDoc
  | RemoveProofWith
  | RemoveProofWithDoc
  | IdProofTransformation
  | IdDocTransformation
  | ConstructiviseGeocoq
  | ConstructivisationPost
  | RocqToLean
[@@deriving show { with_path = false }, enum]

type statistic_kind =
  | CountInduction
  | CountProofStatus
  | ListLemmaNames
  | ListStableLemmas
  | ListLemmaAndAxioms
  | ListLemmaAndDependencies
  | ListLemmaAndRequirements
  | GetProofTerms
[@@deriving show { with_path = false }, enum]

type dependencies_action =
  | NoAction
  | CompileDependencies
  | TransformDependencies
[@@deriving show { with_path = false }, enum]

type output_format = Text | Json [@@deriving show { with_path = false }]

type progress = private { current_file_count : int; total_file_count : int }
[@@deriving show { with_path = false }]

type verbosity = Quiet | Normal | Verbose

type transformation_configuration = private {
  progress : progress option;
  verbosity : verbosity;
  transformation_steps : transformation_kind list;
  reverse_order : bool;
  output_filename : string;
  save_vo : bool;
  summary : bool;
}

type statistic_configuration = private {
  format : output_format;
  statistic_kind : statistic_kind;
}

type t = private
  | StatisticAction of statistic_configuration
  | TransformationAction of transformation_configuration

val create_progress : int -> int -> (progress, Error.t) result
val camel_to_snake : string -> string
val transformation_kind_to_string : transformation_kind -> string
val statistic_kind_to_string : statistic_kind -> string
val dependencies_action_to_string : dependencies_action -> string
val output_format_to_string : output_format -> string
val all_transformation_kinds : transformation_kind list
val all_statistic_kinds : statistic_kind list
val all_dependencies_action : dependencies_action list
val transformations_list : string list
val statistics_list : string list
val suggest_spelling : string -> string list -> string option
val arg_to_output_format : string -> (output_format, Error.t) result
val arg_to_transformation_kind : string -> (transformation_kind, Error.t) result
val arg_to_statistic_kind : string -> (statistic_kind, Error.t) result
val arg_to_dependencies_action : string -> (dependencies_action, Error.t) result

val verbosity_of_flags :
  verbose:bool -> quiet:bool -> (verbosity, Error.t) result

val parse_transformation_steps :
  string -> (transformation_kind list, Error.t) result

val transformation_steps_to_string : transformation_kind list -> string

val statistic_configuration_of_env :
  Env.t -> (statistic_configuration, Error.t) result

val statistic_configuration_to_env : statistic_configuration -> Env.t
val progress_of_env : Env.t -> (progress option, Error.t) result

val transformation_configuration_of_env :
  Env.t -> (transformation_configuration, Error.t) result

val of_env : string array -> (t, Error.t) result
val to_env : ?inherited:string array -> t -> string array
