import ChoosingOneAcceptingCertificate

namespace CompactFusion.ProofTree

variable {I Z : Type*} {D : DAG I Z} {x : Z} {g a b : I}

def Live (D : DAG I Z) (Y : Z → Prop) (g : I) (z : Z) :=
  Cert D z (fun i => somewhere Y (D.val i)) g

/-- The two settings can disagree on all the private exceptions. No common
negative need even agree on the input literals of the chosen proof. -/
theorem two_probes {y z : Z} {Y : Z → Prop}
    (openTop : D.val g x) (n₁ : Y y) (n₂ : Y z)
    {A B : I → Prop} (apart : ∀ i, A i → B i → False)
    (fall₁ : ∀ i, D.val i x → ¬ D.val i y → A i)
    (fall₂ : ∀ i, D.val i x → ¬ D.val i z → B i) :
    Live D Y g x := by
  apply preserve (D := D) _ _ openTop
  intro i t
  by_cases u : D.val i y
  · exact ⟨y, n₁, u⟩
  by_cases v : D.val i z
  · exact ⟨z, n₂, v⟩
  exact False.elim (apart i (fall₁ i t u) (fall₂ i t v))

/-- For a monotone restriction, the external size bound is used only to
supply the accepted negative. The transfer premise concerns the pruned DAG. -/
theorem raise_to_top {Y R : Z → Prop}
    (leak : ∃ z, R z ∧ Y z ∧ D.val g z)
    (raise : ∀ z, R z → Live D Y g z → Live D Y g x) :
    Live D Y g x := by
  obtain ⟨z, hz, nz, v⟩ := leak
  exact raise z hz (preserve (fun _ t => ⟨z, nz, t⟩) g v)

variable {K : I → Prop}

theorem cert_and (e : D.node g = .meet a b) :
    Cert D x K g ↔ K g ∧ Cert D x K a ∧ Cert D x K b := by
  constructor
  · intro t
    cases t with
    | meet eq h u v =>
      rw [eq] at e
      cases e
      exact ⟨h, u, v⟩
    | source eq _ _ | fst eq _ _ | snd eq _ _ => rw [eq] at e; contradiction
  · exact fun ⟨k, u, v⟩ => .meet e k u v

theorem cert_or (e : D.node g = .join a b) :
    Cert D x K g ↔ K g ∧ (Cert D x K a ∨ Cert D x K b) := by
  constructor
  · intro t
    cases t with
    | fst eq h u =>
      rw [eq] at e
      cases e
      exact ⟨h, .inl u⟩
    | snd eq h u =>
      rw [eq] at e
      cases e
      exact ⟨h, .inr u⟩
    | source eq _ _ | meet eq _ _ _ => rw [eq] at e; contradiction
  · rintro ⟨k, u | v⟩
    · exact .fst e k u
    · exact .snd e k v

/-- One can bypass the negative literal feeding an OR when the other
incoming signal at the AND implies its complement. The keep constants
are still the original ones, including at the OR. -/
theorem bypass_negative {p q neg : I}
    (e : D.node g = .meet p q) (f : D.node q = .join neg a)
    (inc : D.val p x → ¬ D.val neg x) :
    Cert D x K g ↔ K g ∧ Cert D x K p ∧ K q ∧ Cert D x K a := by
  rw [cert_and e, cert_or f]
  constructor
  · rintro ⟨kg, u, kq, v | t⟩
    · exact False.elim (inc u.value v.value)
    · exact ⟨kg, u, kq, t⟩
  · exact fun ⟨kg, u, kq, t⟩ => ⟨kg, u, kq, .inr t⟩

/-- Freezing a first use can leave a common AND gate and its own OR
literal. This removes the negative occurrence in every pruned copy that
retains both raw input signs. -/
theorem bypass_pair {p q neg : I}
    (e : D.node g = .join p q) (f : D.node q = .meet neg a)
    (pair : Cert D x K neg ↔ ¬ Cert D x K p) :
    Cert D x K g ↔ K g ∧ (Cert D x K p ∨ (K q ∧ Cert D x K a)) := by
  rw [cert_or e, cert_and f, pair]
  constructor
  · rintro ⟨kg, h | ⟨kq, _, u⟩⟩
    · exact ⟨kg, .inl h⟩
    · exact ⟨kg, .inr ⟨kq, u⟩⟩
  · rintro ⟨kg, h | ⟨kq, u⟩⟩
    · exact ⟨kg, .inl h⟩
    · by_cases ok : Cert D x K p
      · exact ⟨kg, .inl ok⟩
      · exact ⟨kg, .inr ⟨kq, ok, u⟩⟩

#print axioms two_probes
#print axioms raise_to_top
#print axioms bypass_negative
#print axioms bypass_pair

end CompactFusion.ProofTree
