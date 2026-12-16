Lemma pick (P : Prop) (n : nat) : (n = n -> P) -> P.
Proof.
  intro H.
  exact (H eq_refl).
Qed.

Lemma assert_prefix (P Q : Prop) (H : P -> False) (HP : Q -> P) : Q -> False.
Proof.
  assert (HQ : Q -> False) by
    (intro HQ'; apply H, pick with 0; exact (fun _ => HP HQ')).
  exact HQ.
Qed.
