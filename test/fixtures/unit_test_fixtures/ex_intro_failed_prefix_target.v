Lemma intro_failed_prefix (P : Prop) : P -> P.
Proof.
  try (fail; intro).
  intro H.
  try intro.
  assumption.
Qed.
