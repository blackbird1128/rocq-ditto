Lemma equivalent_diags : forall A : nat, forall P : nat -> Prop,
  (forall x n : nat, n = n -> P x) -> P A /\ P A.
Proof.
  split; apply H with 0; reflexivity.
Qed.
