let[@inline] head_opt (l : 'a list) : 'a option =
  match l with [] -> None | a :: _ -> Some a

let take (n : int) (l : 'a list) : 'a list =
  let[@tail_mod_cons] rec aux (n : int) (l : 'a list) =
    match (n, l) with 0, _ | _, [] -> [] | n, x :: l -> x :: aux (n - 1) l
  in
  if n < 0 then invalid_arg "List.take";
  aux n l

let drop (n : int) (l : 'a list) : 'a list =
  let rec aux (i : int) = function
    | _ :: l when i < n -> aux (i + 1) l
    | rest -> rest
  in
  if n < 0 then invalid_arg "List.drop";
  aux 0 l

let take_while (p : 'a -> bool) (l : 'a list) : 'a list =
  let[@tail_mod_cons] rec aux = function
    | x :: l when p x -> x :: aux l
    | _ -> []
  in
  aux l

let rec drop_while (p : 'a -> bool) = function
  | x :: l when p x -> drop_while p l
  | rest -> rest

let split_while (p : 'a -> bool) (l : 'a list) : 'a list * 'a list =
  let rec aux acc_before acc_after = function
    | [] -> (List.rev acc_before, acc_after)
    | x :: tail when p x -> aux (x :: acc_before) tail tail
    | _ :: _ -> (List.rev acc_before, acc_after)
  in
  aux [] l l

let split_while_with_last (p : 'a -> bool) (l : 'a list) :
    'a list * 'a option * 'a list =
  let rec loop rev_before last = function
    | x :: tail when p x -> loop (x :: rev_before) (Some x) tail
    | after -> (List.rev rev_before, last, after)
  in
  loop [] None l

let split_around (p : 'a -> bool) (l : 'a list) :
    ('a list * 'a * 'a list) option =
  let rec aux acc_before = function
    | [] -> None
    | x :: tail when p x -> Some (List.rev acc_before, x, tail)
    | x :: tail -> aux (x :: acc_before) tail
  in
  aux [] l

let rec last (l : 'a list) : 'a option =
  match l with
  | [] -> None
  | [ x ] -> Some x
  | _ :: tail -> (last [@tailcall]) tail

let last_and_len (lst : 'a list) : 'a option * int =
  let rec aux (last : 'a option) (count : int) = function
    | [] -> (last, count)
    | x :: xs -> (aux [@tailcall]) (Some x) (count + 1) xs
  in
  aux None 0 lst

let split_last (l : 'a list) : ('a list * 'a) option =
  let rec aux (acc : 'a list) = function
    | [] -> None
    | [ x ] -> Some (List.rev acc, x)
    | x :: xs -> (aux [@tailcall]) (x :: acc) xs
  in
  aux [] l

let split_head_last (l : 'a list) : ('a * 'a list * 'a) option =
  match split_last l with
  | None -> None
  | Some (body, last) -> (
      match body with hd :: middle -> Some (hd, middle, last) | _ -> None)

let find_index (f : 'a -> bool) (xs : 'a list) : int option =
  let rec aux i = function
    | [] -> None
    | x :: rest -> if f x then Some i else (aux [@tailcall]) (i + 1) rest
  in
  aux 0 xs

let find_error (f : 'a -> bool) (l : 'a list) : ('a, Error.t) result =
  match List.find_opt f l with
  | Some x -> Ok x
  | None -> Error.string_to_or_error "Element not found in the list"

let find_last_opt (p : 'a -> bool) (l : 'a list) : 'a option =
  List.fold_left (fun acc x -> if p x then Some x else acc) None l

let count (p : 'a -> bool) (l : 'a list) : int =
  List.fold_left (fun acc x -> if p x then acc + 1 else acc) 0 l

let dedup (l : 'a list) : 'a list =
  let seen = Hashtbl.create 16 in
  let rec aux acc = function
    | [] -> List.rev acc
    | x :: tl ->
        if Hashtbl.mem seen x then aux acc tl
        else (
          Hashtbl.add seen x ();
          aux (x :: acc) tl)
  in
  aux [] l

let option_all (xs : 'a option list) : 'a list option =
  let rec go acc = function
    | [] -> Some (List.rev acc)
    | None :: _ -> None
    | Some x :: tl -> go (x :: acc) tl
  in
  go [] xs

let fold_left_result (f : 'acc -> 'a -> ('acc, 'e) result) (init : 'acc)
    (l : 'a list) : ('acc, 'e) result =
  let rec aux acc = function
    | [] -> Ok acc
    | x :: tail -> (
        match f acc x with
        | Ok new_acc -> aux new_acc tail
        | Error err -> Error err)
  in
  aux init l

let map_result (f : 'a -> ('b, 'e) result) (l : 'a list) : ('b list, 'e) result
    =
  let rec aux acc = function
    | [] -> Ok (List.rev acc)
    | x :: tail -> (
        match f x with Ok y -> aux (y :: acc) tail | Error err -> Error err)
  in
  aux [] l

(* HACK: for now use exceptions, later add proper length missmatch arg to return error *)
let map2_result (f : 'a -> 'b -> ('c, 'e) result) (xs : 'a list) (ys : 'b list)
    =
  let rec aux acc xs ys =
    match (xs, ys) with
    | [], [] -> Ok (List.rev acc)
    | x :: xs, y :: ys -> (
        match f x y with Ok z -> aux (z :: acc) xs ys | Error err -> Error err)
    | _ -> invalid_arg "List_utils.map2_result"
  in
  aux [] xs ys

let exists_result (p : 'a -> (bool, 'e) result) (l : 'a list) :
    (bool, 'e) result =
  let rec aux = function
    | [] -> Ok false
    | x :: tail -> (
        let p_res = p x in
        match p_res with
        | Ok b when b -> Ok b
        | Error err -> Error err
        | Ok _ -> aux tail)
    (* b is false here *)
  in
  aux l

let filter_result (p : 'a -> (bool, 'e) result) (l : 'a list) :
    ('a list, 'e) result =
  let rec aux acc = function
    | [] -> Ok (List.rev acc)
    | x :: tail -> (
        let p_res = p x in
        match p_res with
        | Ok b -> if b then aux (x :: acc) tail else aux acc tail
        | Error err -> Error err)
  in
  aux [] l

let result_all (l : ('a, 'e) result list) : ('a list, 'e) result =
  let rec aux acc l =
    match l with
    | Error e :: _ -> Error e
    | Ok x :: tail -> aux (x :: acc) tail
    | [] -> Ok (List.rev acc)
  in
  aux [] l

let concat_result (l : ('a list, 'e) result list) : ('a list, 'e) result =
  let rec aux acc = function
    | [] -> Ok (List.rev acc)
    | Error e :: _ -> Error e
    | Ok xs :: tl -> aux (List.rev_append xs acc) tl
  in
  aux [] l

let concat_map_result (f : 'a -> ('b list, 'e) result) (l : 'a list) :
    ('b list, 'e) result =
  let rec aux acc = function
    | [] -> Ok (List.rev acc)
    | x :: xs -> (
        match f x with
        | Error e -> Error e
        | Ok ys ->
            (* prepend ys (in order) onto acc *)
            aux (List.rev_append ys acc) xs)
  in
  aux [] l

let map_option (f : 'a -> 'b option) (l : 'a list) : 'b list option =
  let rec aux acc = function
    | [] -> Some (List.rev acc)
    | x :: tail -> (
        match f x with Some y -> aux (y :: acc) tail | None -> None)
  in
  aux [] l

let expect_non_empty (l : 'a list) : ('a list, Error.t) result =
  match l with
  | [] -> Error.string_to_or_error "Expected a non-empty list2"
  | _ -> Ok l

let map2_pad ?(pad1 = None) ?(pad2 = None) (f : 'a -> 'b -> 'c) (l1 : 'a list)
    (l2 : 'b list) : 'c list =
  let rec aux (acc : 'c list) (l1 : 'a list) (l2 : 'b list) =
    match (l1, l2) with
    | x1 :: t1, x2 :: t2 -> aux (f x1 x2 :: acc) t1 t2
    | [], x2 :: t2 -> (
        match pad1 with
        | Some d1 -> aux (f d1 x2 :: acc) [] t2
        | None -> aux acc [] t2)
    | x1 :: t1, [] -> (
        match pad2 with
        | Some d2 -> aux (f x1 d2 :: acc) t1 []
        | None -> aux acc t1 [])
    | [], [] -> List.rev acc
  in
  aux [] l1 l2
