let intro_pattern_of_varname (varname : string) :
    Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t =
  CAst.make
    (Tactypes.IntroNaming (Namegen.IntroIdentifier (Names.Id.of_string varname)))

let pair_intro_pattern
    (left_pattern : Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t)
    (right_pattern : Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t)
    : Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t =
  CAst.make
    (Tactypes.IntroAction
       (Tactypes.IntroOrAndPattern
          (Tactypes.IntroOrPattern [ [ left_pattern; right_pattern ] ])))

let intro_pattern_to_or_and_intro_pattern
    (pattern : Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t) :
    Constrexpr.constr_expr Tactypes.or_and_intro_pattern_expr CAst.t option =
  match pattern.v with
  | Tactypes.IntroAction (Tactypes.IntroOrAndPattern pat) ->
      Some (pat |> CAst.make)
  | _ -> None

let split_and_or_intro_pattern
    (pattern : Constrexpr.constr_expr Tactypes.or_and_intro_pattern_expr) :
    (Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t
    * Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t)
    option =
  match pattern with
  | Tactypes.IntroOrPattern [ [ a; b ] ] | Tactypes.IntroAndPattern [ a; b ] ->
      Some (a, b)
  | _ -> None

let split_intro_action
    (action_pattern : Constrexpr.constr_expr Tactypes.intro_pattern_action_expr)
    :
    (Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t
    * Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t)
    option =
  match action_pattern with
  | Tactypes.IntroWildcard -> None
  | Tactypes.IntroOrAndPattern or_and_pattern ->
      split_and_or_intro_pattern or_and_pattern
  | Tactypes.IntroInjection _ -> None
  | Tactypes.IntroApplyOn (_, _) -> None
  | Tactypes.IntroRewrite _ -> None

let split_intro_pattern
    (pattern : Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t) :
    (Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t
    * Constrexpr.constr_expr Tactypes.intro_pattern_expr CAst.t)
    option =
  match pattern.v with
  | Tactypes.IntroForthcoming _ -> None
  | Tactypes.IntroNaming _ -> None
  | Tactypes.IntroAction intro_action_pattern ->
      split_intro_action intro_action_pattern
