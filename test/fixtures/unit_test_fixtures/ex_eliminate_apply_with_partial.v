Lemma partial_application
  (P : nat -> Prop)
  (Q : Prop)
  (H : forall x y : nat, P x -> P y -> Q)
  (H2 : P 2)
  (H3 : P 3) :
  Q.
Proof.
  apply (H 2) with 3.
  - exact H2.
  - exact H3.
Qed.
