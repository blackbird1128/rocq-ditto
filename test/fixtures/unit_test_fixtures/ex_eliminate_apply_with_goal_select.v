
Lemma goal_selector: forall A B: nat, forall (P: nat ->  Prop), (forall x n : nat, n = n ->  P x) -> True /\ P B.
Proof.
  split.
  2: apply H with 0; reflexivity.
  exact I.
Qed.
