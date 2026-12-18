val head_opt : 'a list -> 'a option
val take : int -> 'a list -> 'a list
val drop : int -> 'a list -> 'a list
val take_while : ('a -> bool) -> 'a list -> 'a list
val drop_while : ('a -> bool) -> 'a list -> 'a list
val split_while : ('a -> bool) -> 'a list -> 'a list * 'a list

val split_while_with_last :
  ('a -> bool) -> 'a list -> 'a list * 'a option * 'a list

val split_around : ('a -> bool) -> 'a list -> ('a list * 'a * 'a list) option
val last : 'a list -> 'a option
val last_and_len : 'a list -> 'a option * int
val split_last : 'a list -> ('a list * 'a) option
val split_head_last : 'a list -> ('a * 'a list * 'a) option
val find_index : ('a -> bool) -> 'a list -> int option
val find_error : ('a -> bool) -> 'a list -> ('a, Error.t) result
val find_last_opt : ('a -> bool) -> 'a list -> 'a option
val count : ('a -> bool) -> 'a list -> int
val dedup : 'a list -> 'a list
val option_all : 'a option list -> 'a list option

val fold_left_result :
  ('acc -> 'a -> ('acc, 'e) result) -> 'acc -> 'a list -> ('acc, 'e) result

val map_result : ('a -> ('b, 'e) result) -> 'a list -> ('b list, 'e) result

val map2_result :
  ('a -> 'b -> ('c, 'e) result) -> 'a list -> 'b list -> ('c list, 'e) result

val exists_result : ('a -> (bool, 'e) result) -> 'a list -> (bool, 'e) result
val filter_result : ('a -> (bool, 'e) result) -> 'a list -> ('a list, 'e) result
val result_all : ('a, 'e) result list -> ('a list, 'e) result
val concat_result : ('a list, 'e) result list -> ('a list, 'e) result

val concat_map_result :
  ('a -> ('b list, 'e) result) -> 'a list -> ('b list, 'e) result

val map_option : ('a -> 'b option) -> 'a list -> 'b list option
val expect_non_empty : 'a list -> ('a list, Error.t) result

val map2_pad :
  ?pad1:'a option ->
  ?pad2:'b option ->
  ('a -> 'b -> 'c) ->
  'a list ->
  'b list ->
  'c list
