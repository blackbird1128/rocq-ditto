Lemma bar : forall P, P \/ P ->  P.
Proof.
  tauto.
Qed.

Lemma foo : forall P Q, P /\ Q ->  Q.
Proof.
  tauto.
Qed.
