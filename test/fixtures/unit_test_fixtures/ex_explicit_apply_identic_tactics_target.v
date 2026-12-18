
Lemma identical_tactic : forall A B : nat, forall P : nat -> Prop,
  (forall x n : nat, n = n -> P x) -> P A /\ P B.
Proof.
  intros.
  split; [ apply (H A 0) | apply (H B 0) ]; reflexivity.
Qed.
