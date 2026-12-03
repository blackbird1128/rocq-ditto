Lemma bar : forall P Q, P ->  P \/ Q.
Proof.
  tauto.
Qed.

Lemma foo : forall P Q, P ->  Q ->  P /\ Q.
Proof.
  tauto.
Qed.

Create HintDb FooDB.
Hint Resolve bar: FooDB.
Hint Resolve foo : FooDB.
