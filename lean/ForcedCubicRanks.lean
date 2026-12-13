import Mathlib.Order.Interval.Finset.Fin

/-! A data name comparable with every other name has the same measured
rank in every compatible order. An information set of such names recovers
the common chart even if no complete order was reconstructed. -/

namespace ForcedCubicRanks

variable {A : Type} [Fintype A] {n : ℕ} (R : A → A → Prop) [DecidableRel R]

def pos (x : A) : ℕ := (Finset.univ.filter fun y => R y x).card

def visible (x : A) : Prop := ∀ y, y = x ∨ R y x ∨ R x y

theorem position (rank : A ≃ Fin n)
    (extendsR : ∀ i j, R i j → rank i < rank j)
    {x : A} (hx : visible R x) :
    pos R x = (rank x).val := by
  let s := Finset.univ.filter fun y => R y x
  have hs : s.map rank.toEmbedding = Finset.Iio (rank x) := by
    ext z
    rw [Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact extendsR _ _ (Finset.mem_filter.mp hy).2
    · intro h
      obtain ⟨y, rfl⟩ := rank.surjective z
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rcases hx y with rfl | hy | hy
      · exact False.elim (lt_irrefl _ h)
      · exact hy
      · exact False.elim (not_lt_of_ge (extendsR _ _ hy).le h)
  change s.card = _
  rw [← Finset.card_map rank.toEmbedding, hs, Fin.card_Iio]

theorem identify {T V : Type} (encode : T → ℕ → V) (known : A → Prop)
    (vis : ∀ i, known i → visible R i)
    (separates : ∀ t u, (∀ i, known i → encode t (pos R i) = encode u (pos R i)) → t = u)
    (rank : A ≃ Fin n) (extendsR : ∀ i j, R i j → rank i < rank j)
    (datum : A → V) (t u : T)
    (actual : ∀ i, known i → encode t (rank i).val = datum i)
    (trial : ∀ i, known i → encode u (pos R i) = datum i) : t = u := by
  apply separates
  intro i hi
  rw [trial i hi, position R rank extendsR (vis i hi), actual i hi]

#print axioms position
#print axioms identify
end ForcedCubicRanks
