
Lemma second_branch: forall A B: nat, forall (P: nat ->  Prop), (forall x n : nat, n = n ->  P x) -> True /\ P B.
  split; [ exact I | apply (H _ 0); reflexivity ].
Qed.
