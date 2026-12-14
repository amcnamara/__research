import Std

namespace ImperfectDemandReadout

/-- X is the real color and Y the shifted color. U,V are the two
other groups at the outgoing vertex. No assumption of at most one. -/
def Passes (X Y U V : Nat → Prop) (b : Bool) : Prop :=
  (∃ i < 3, X i) ∧ (∃ i < 3, U i) ∧ (∃ i < 3, V i) ∧
  (∀ i < 3, X i → Y (if b then (i+2)%3 else i)) ∧
  (∀ y < 3, ∀ u < 3, ∀ v < 3, Y y → U u → V v → (y+u+v)%3 = 0)

theorem incompatible {X Y U V : Nat → Prop}
    (left : Passes X Y U V false) (right : Passes X Y U V true) : False := by
  rcases left with ⟨⟨i,hi,x⟩, ⟨u,hu,w⟩, ⟨v,hv,z⟩, l, rule⟩
  have a : Y i := l i hi x
  have b : Y ((i+2)%3) := right.2.2.2.1 i hi x
  have first := rule i hi u hu v hv a w z
  have second := rule _ (by omega) u hu v hv b w z
  omega

/-- The estimate reports a true literal precisely when that test passes. -/
theorem mismatch {X Y U V : Nat → Prop} {prediction actual : Bool}
    (reads : prediction = true ↔ Passes X Y U V true)
    (wrong : prediction ≠ actual) : ¬ Passes X Y U V actual := by
  intro ok
  cases actual with
  | true => exact wrong (reads.mpr ok)
  | false =>
    have eq : prediction = true := by cases prediction <;> simp_all
    exact incompatible ok (reads.mp eq)

/-- Opposite coefficient endpoints differ at two complete copies. -/
theorem cost (x y a b : Nat) (hx : x ≤ 135) (hy : y ≤ 135)
    (e : x+y ≤ a) (f : 270-x-y ≤ b) : 270 ≤ a+b ∧ 135 ≤ max a b := by
  omega

theorem commonWord (a b : Nat) (one : 135 ≤ a+b) : 68 ≤ max a b := by omega

/-- An anchor quarter is short enough for arbitrary values and large
enough to control at least half as many trits as a single mask. -/
theorem quarter (d K J t s L r : Nat) (base : 66 ≤ d)
    (lo : 2*d ≤ K) (hi : 100*K < 256*d) (size : J = K+1+d)
    (first : J/4 ≤ t) (last : t ≤ (J+3)/4)
    (count : L+r = (d+1)*s) : t ≤ d ∧ L ≤ 2*(t*s) ∧ 2*L ≤ J*s := by
  have h : d+1 ≤ 2*t := by omega
  have w : 2*(d+1) ≤ J := by omega
  have a := Nat.mul_le_mul_right s h
  have b := Nat.mul_le_mul_right s w
  rw [Nat.mul_assoc] at a b
  omega

/-- The coefficient of the uniform-mask average after cubing the
per-trit bound at weight 1/4. -/
theorem volume : 2*4*3^3 = 6^3 := by decide

theorem characterBudget (P k T M : Nat) (size : P ≤ 4*k) (fee : 128*T ≤ k)
    (gen : M * 128^P ≤ 256^T * 129^P) : M^8 ≤ 2^k := by
  have h : (256^T * 129^P)^80 ≤ ((2^k)^10 * (128^P)^80) := by
    calc
      _ = 2^(8*T*80) * (129^80)^P := by
        rw [Nat.mul_pow, Nat.pow_mul 2, Nat.pow_mul 2, ← Nat.pow_mul 129 P,
          Nat.mul_comm P, Nat.pow_mul 129]
      _ ≤ 2^(8*T*80) * (2*128^80)^P :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 2^(8*T*80 + P) * (128^P)^80 := by
        rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_mul 128 80,
          Nat.mul_comm 80, Nat.pow_mul 128]
      _ ≤ (2^k)^10 * (128^P)^80 := by
        rw [← Nat.pow_mul 2]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have e := Nat.le_trans (Nat.pow_le_pow_left gen 80) h
  rw [Nat.mul_pow] at e
  apply Nat.le_of_not_lt
  intro bad
  have greater := Nat.pow_lt_pow_left bad (by decide : 10 ≠ 0)
  rw [← Nat.pow_mul M] at greater
  have pos : 0 < (128^P)^80 := Nat.pow_pos (Nat.pow_pos (by decide))
  exact (Nat.not_lt.mpr e) (Nat.mul_lt_mul_of_pos_right greater pos)

#print axioms incompatible
#print axioms mismatch
#print axioms cost
#print axioms commonWord
#print axioms quarter
#print axioms volume
#print axioms characterBudget
end ImperfectDemandReadout
