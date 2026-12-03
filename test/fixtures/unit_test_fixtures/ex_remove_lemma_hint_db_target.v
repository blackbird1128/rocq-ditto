Lemma bar : forall P Q, P ->  P \/ Q.
Proof.
  tauto.
Qed.

Create HintDb FooDB.
Hint Resolve bar: FooDB.
