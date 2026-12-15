import Init

namespace TwoPoolParityProjection

abbrev Bits (ι : Type) := ι → Bool
def plus {ι} (x y : Bits ι) : Bits ι := fun i => xor (x i) (y i)
def zero {ι} : Bits ι := fun _ => false

variable {ι ν : Type}

theorem cancel {x y : Bits ι} : plus x y = zero ↔ x = y := by
  constructor
  · intro h
    funext i
    have k := congrFun h i
    change xor (x i) (y i) = false at k
    simpa using k
  · rintro rfl
    funext i
    change xor (x i) (x i) = false
    cases x i <;> rfl

/-- The implementation verifies the kernel on the real span only.
A single known color parity suffices to distinguish a nonzero shift. -/
theorem real {V : Bits ι → Prop} (draw : Bits ι → Bits ν)
    (color : Bits ι → Bool) (shift : Bits ι)
    (closed : ∀ x y, V x → V y → V (plus x y))
    (linear : ∀ x y, V x → V y → draw (plus x y) = plus (draw x) (draw y))
    (odd : ∀ x y, V x → V y → color (plus x y) = xor (color x) (color y))
    (kernel : ∀ z, V z → draw z = zero → z = zero ∨ z = shift)
    (visible : shift = zero ∨ color shift = true)
    {x y} (hx : V x) (hy : V y) :
    (draw x = draw y ∧ color x = color y) ↔ x = y := by
  constructor
  · rintro ⟨himage, hcolor⟩
    have h := kernel _ (closed _ _ hx hy)
      ((linear _ _ hx hy).trans (cancel.mpr himage))
    apply cancel.mp
    rcases h with h | h
    · exact h
    · rcases visible with hz | ht
      · exact h.trans hz
      · rw [← h, odd _ _ hx hy, hcolor] at ht
        simp at ht
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- If the spare span intersects the real span trivially, an arbitrary
representative of a target gives the same private and real sums. -/
theorem split {V S : Bits ι → Prop}
    (vc : ∀ x y, V x → V y → V (plus x y))
    (sc : ∀ x y, S x → S y → S (plus x y))
    (disjoint : ∀ z, V z → S z → z = zero)
    {x y a b} (hx : V x) (hy : V y) (ha : S a) (hb : S b)
    (eq : plus x a = plus y b) : x = y ∧ a = b := by
  have t : plus x y = plus a b := by
    funext i
    have h := congrFun eq i
    change xor (x i) (a i) = xor (y i) (b i) at h
    change xor (x i) (y i) = xor (a i) (b i)
    generalize x i = c, y i = d, a i = e, b i = f at *
    cases c <;> cases d <;> cases e <;> cases f <;> first | rfl | contradiction
  have g := disjoint _ (vc _ _ hx hy) (t.symm ▸ sc _ _ ha hb)
  exact ⟨cancel.mp g, cancel.mp (t.symm.trans g)⟩

#print axioms real
#print axioms split
end TwoPoolParityProjection
