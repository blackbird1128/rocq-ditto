Lemma pick (n : nat) : n = n -> True.
Proof. exact (fun _ => I). Qed.

Lemma apply_failed_prefix : True.
Proof.
  try (fail; apply pick with 0).
  solve [fail; apply pick with 1 | apply pick with 2; exact eq_refl].
Qed.
