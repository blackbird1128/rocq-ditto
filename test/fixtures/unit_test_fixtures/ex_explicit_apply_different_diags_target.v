
Lemma different_diags : forall A B : nat, forall P : nat -> Prop,
  (forall x n : nat, n = n -> P x) -> P A /\ P B.
Proof.
  split; apply H with 0; reflexivity.
Qed.
