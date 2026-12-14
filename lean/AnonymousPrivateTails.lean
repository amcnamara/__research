import Mathlib.Tactic

namespace AnonymousPrivateTails

/-- A private direction with no reserve entries left sees exactly one ray. -/
theorem uniqueOwner {I E : Type*} [DecidableEq I]
    (B S V : Finset I) (mark : I → Option E) (e f : E)
    (hs : S ⊆ B) (hv : V ⊆ B) (gap : B.card < S.card + V.card)
    (known : ∀ i ∈ V, mark i = some e)
    (sound : ∀ i ∈ B, mark i = none ∨ mark i = some e) :
    (∃ i ∈ S, mark i = some f) ↔ f = e := by
  constructor
  · rintro ⟨i, hi, h⟩
    rcases sound i (hs hi) with x | x
    · simp [x] at h
    · exact Option.some.inj (h.symm.trans x)
  · rintro rfl
    have le := Finset.card_le_card (Finset.union_subset hs hv)
    have sum := Finset.card_union_add_card_inter S V
    have pos : 0 < (S ∩ V).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp pos
    obtain ⟨a, b⟩ := Finset.mem_inter.mp hi
    exact ⟨i, a, known i b⟩

/-- A zero entry of every private basis row already shows the signed constant. -/
theorem visibleIfMissed {F J : Type*} [Field F] [Fintype J]
    (scalar sign : F) (h : scalar ≠ 0) (hs : sign ≠ 0)
    (u t : J → F) (miss : ∀ j, t j = 0) :
    sign * scalar + ∑ j, u j * t j ≠ 0 := by
  simp [miss, hs, h]

/-- Coverage needs no matching of the separately filled reserve sets. -/
theorem crossReserve {I E : Type*} (owner : I → E)
    (R S : Set I) (L M : E → Prop) (X Y : I → Prop)
    (covered : ∀ e, L e ∨ M e)
    (left : ∀ i, i ∈ R → X i) (right : ∀ i, i ∈ S → Y i)
    (onX : ∀ i, i ∉ R → L (owner i) → X i)
    (onY : ∀ i, i ∉ S → M (owner i) → Y i) :
    ∀ i, X i ∨ Y i := by
  intro i
  by_cases h : i ∈ R
  · exact Or.inl (left i h)
  by_cases k : i ∈ S
  · exact Or.inr (right i k)
  exact Or.imp (onX i h) (onY i k) (covered (owner i))

#print axioms uniqueOwner
#print axioms visibleIfMissed
#print axioms crossReserve
end AnonymousPrivateTails
