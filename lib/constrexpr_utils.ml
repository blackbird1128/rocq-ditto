let constrexpr_to_string (x : Constrexpr.constr_expr) : string =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let pp = Ppconstr.pr_constr_expr env sigma x in
  Pp.string_of_ppcmds pp

let constrexpr_of_string (repr : string) :
    (Constrexpr.constr_expr, Error.t) result =
  let parse_constr =
    CErrors.to_result ~f:(Procq.parse_string Procq.Constr.constr_eoi)
  in
  parse_constr repr |> Result.map_error Error.of_iexn

let get_cref_qualid (x : Constrexpr.constr_expr) : Libnames.qualid option =
  match x.v with Constrexpr.CRef (qualid, _) -> Some qualid | _ -> None

let rec get_fun_name_in_constrexpr (term : Constrexpr.constr_expr) :
    Libnames.qualid option =
  match term.v with
  | Constrexpr.CRef (q, _) -> Some q
  | Constrexpr.CApp (func, _) -> get_fun_name_in_constrexpr func
  | Constrexpr.CAppExpl ((q, _), _) -> Some q
  | _ -> None

let get_fun_names_in_constrexpr (term : Constrexpr.constr_expr) :
    Libnames.qualid list =
  Constrexpr_fold.fold
    (fun x acc ->
      match get_fun_name_in_constrexpr x with
      | Some qualid -> qualid :: acc
      | None -> acc)
    [] term

let get_func_args (x : Constrexpr.constr_expr) : Constrexpr.constr_expr list =
  match x.v with Constrexpr.CApp (_, args) -> List.map fst args | _ -> []

let decompose_application (lemma : Constrexpr.constr_expr) :
    (Libnames.qualid * Constrexpr.constr_expr list) option =
  let rec aux (acc : Constrexpr.constr_expr list)
      (expr : Constrexpr.constr_expr) =
    match expr.v with
    | CRef (qualid, _) -> Some (qualid, acc)
    | CApp (func, args) -> aux (List.map fst args @ acc) func
    | CAppExpl ((qualid, _), args) -> Some (qualid, args @ acc)
    | _ -> None
  in
  aux [] lemma

let make_ref (name : string) : Constrexpr.constr_expr =
  let qualid = Libnames.qualid_of_ident (Names.Id.of_string name) in
  CAst.make (Constrexpr.CRef (qualid, None))

let make_imp (premise : Constrexpr.constr_expr)
    (conclusion : Constrexpr.constr_expr) : Constrexpr.constr_expr =
  Constrexpr.CNotation
    ( None,
      (Constrexpr.InConstrEntry, "_ -> _"),
      ([ premise; conclusion ], [], [], []) )
  |> CAst.make

let rec get_conclusion (expr : Constrexpr.constr_expr) :
    Constrexpr.constr_expr option =
  match expr.v with
  | Constrexpr.CProdN (_, body) -> get_conclusion body
  | Constrexpr.CLetIn (_, _, _, body) -> get_conclusion body
  | Constrexpr.CNotation (_, (_, notation_key), (args, _, _, _)) ->
      if notation_key = "_ -> _" then (
        match args with
        | [ _; right ] -> get_conclusion right
        | _ ->
            Logs.debug (fun m ->
                m
                  "fun: get_proof_conclusion\n\
                   You should never see this message\n\
                   Please fill an issue");
            assert false)
      else Some expr
  | _ -> Some expr

let rec map_conclusion (f : Constrexpr.constr_expr -> Constrexpr.constr_expr)
    (expr : Constrexpr.constr_expr) : Constrexpr.constr_expr =
  match expr.v with
  | Constrexpr.CProdN (binders, body) ->
      CAst.make ?loc:expr.loc
        (Constrexpr.CProdN (binders, map_conclusion f body))
  | Constrexpr.CLetIn (name, value, typ, body) ->
      CAst.make ?loc:expr.loc
        (Constrexpr.CLetIn (name, value, typ, map_conclusion f body))
  | Constrexpr.CNotation
      ( scope,
        ((_, "_ -> _") as notation),
        ([ premise; body ], terms, pats, binders) ) ->
      CAst.make ?loc:expr.loc
        (Constrexpr.CNotation
           ( scope,
             notation,
             ([ premise; map_conclusion f body ], terms, pats, binders) ))
  | _ -> f expr

let get_premises (expr : Constrexpr.constr_expr) : Constrexpr.constr_expr list =
  let rec aux acc (expr : Constrexpr.constr_expr) =
    match expr.v with
    | Constrexpr.CProdN (_, body) -> aux acc body
    | Constrexpr.CLetIn (_, _, _, body) -> aux acc body
    | Constrexpr.CNotation (_, (_, notation_key), (args, _, _, _)) ->
        if notation_key = "_ -> _" then (
          match args with
          | [ left; right ] -> aux (left :: acc) right
          | _ ->
              Logs.debug (fun m ->
                  m
                    "fun: get_proof_conclusion\n\
                     You should never see this message\n\
                     Please fill an issue");
              assert false)
        else acc
    | _ -> acc
  in
  aux [] expr

let is_constrexpr_c_app_named (x : Constrexpr.constr_expr) (name : string) :
    bool =
  match x.v with
  | Constrexpr.CApp (func, _) ->
      Option.map Libnames.string_of_qualid (get_cref_qualid func) = Some name
  | _ -> false

let rec replace_fun_name_in_constrexpr (old_fun_name : string)
    (new_fun_name : string) (term : Constrexpr.constr_expr) :
    Constrexpr.constr_expr =
  let old_q = Libnames.qualid_of_string old_fun_name in
  let new_q = Libnames.qualid_of_string new_fun_name in

  let matches_ref q = Libnames.qualid_eq q old_q in

  match term.v with
  | Constrexpr.CRef (q, instance_expr_opt) when matches_ref q ->
      CAst.make ?loc:term.loc (Constrexpr.CRef (new_q, instance_expr_opt))
  | Constrexpr.CApp (func, args) ->
      let renamed_func =
        replace_fun_name_in_constrexpr old_fun_name new_fun_name func
      in
      CAst.make ?loc:term.loc (Constrexpr.CApp (renamed_func, args))
  | Constrexpr.CAppExpl ((q, instance_expr_opt), l) when matches_ref q ->
      CAst.make ?loc:term.loc
        (Constrexpr.CAppExpl ((new_q, instance_expr_opt), l))
  | _ -> term

let replace_notation_in_constrexpr (old_notation : string)
    (new_notation : string) (term : Constrexpr.constr_expr) :
    Constrexpr.constr_expr =
  match term.v with
  | CNotation (scope, (entry, key), (l1, ll, pat, binders))
    when key = old_notation ->
      CAst.make
        (Constrexpr.CNotation
           (scope, (entry, new_notation), (l1, ll, pat, binders)))
  | _ -> term
