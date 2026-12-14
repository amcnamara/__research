import Std

namespace DemandMaskReadout

/-- A true input shifts the chosen real color to its predecessor. -/
def Reads (q x y : Nat) (b : Bool) : Prop :=
  (b = false → y = x) ∧ (b = true → y = (x + q - 1) % q)

theorem observed {q x y : Nat} {b : Bool} (prime : q = 3 ∨ q = 5)
    (real : x < q) (source : Reads q x y b) : b = decide (x ≠ y) := by
  cases b with
  | false => simp [source.1 rfl]
  | true =>
    have eq := source.2 rfl
    have ne : x ≠ y := by rcases prime with rfl | rfl <;> omega
    simp [ne]

/-- A readout only uses signs of the first two copies, even in the longer print. -/
def Two (length c : Nat) (x y : Bool) : Prop :=
  let p := ((c+length)*2) % 3
  x = decide (p = 0) ∧ y = decide (p ≤ 1)

theorem decode (l c : Nat) (width : l = 2 ∨ l = 3)
    (small : c < 3) (x y : Bool) (r : Two l c x y) :
    (2*((if x then 0 else 1)+(if y then 0 else 1)) + 3 - l) % 3 = c := by
  unfold Two at r
  cases x <;> cases y <;> simp at r ⊢ <;> omega

/-- Each coefficient is read from two physical pairs. The abstract mask array
is identifiable from the coefficients, as happens for independent generators. -/
theorem unique {Mask Word Slot : Type} (length : Nat) (width : length = 2 ∨ length = 3)
    (coeff : Mask → Slot → Nat) (inj : ∀ a b, (∀ i, coeff a i = coeff b i) → a = b)
    (fits : Mask → Word → Prop) (test : Word → Slot → Bool × Bool)
    (valid : ∀ a w, fits a w → ∀ i, coeff a i < 3 ∧
      Two length (coeff a i) (test w i).1 (test w i).2)
    (a b : Mask) (w : Word) (ok : fits a w) (also : fits b w) : a = b := by
  apply inj
  intro i
  obtain ⟨ha,xa⟩ := valid a w ok i
  obtain ⟨hb,xb⟩ := valid b w also i
  exact (decode _ _ width ha _ _ xa).symm.trans (decode _ _ width hb _ _ xb)

/-- Upper estimate for the number of ternary character frequencies after
clearing the denominator in the substitution bound. -/
theorem smallSupport (P k T count : Nat) (size : P ≤ 4*k) (fee : 8*T ≤ k)
    (gen : count * 32^P ≤ 64^T * 33^P) : count ≤ 2^k := by
  have h : (64^T * 33^P)^16 ≤ (2^k * 32^P)^16 := by
    calc
      _ = 2^(6*T*16) * (33^16)^P := by
        rw [Nat.mul_pow, Nat.pow_mul 2, Nat.pow_mul 2, ← Nat.pow_mul 33 P,
          Nat.mul_comm P, Nat.pow_mul 33]
      _ ≤ 2^(6*T*16) * (2*32^16)^P :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 2^(6*T*16 + P) * (32^P)^16 := by
        rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_mul 32 16,
          Nat.mul_comm 16, Nat.pow_mul 32]
      _ ≤ (2^k * 32^P)^16 := by
        rw [Nat.mul_pow, ← Nat.pow_mul 2]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have e := Nat.le_trans (Nat.pow_le_pow_left gen 16) h
  apply Nat.le_of_not_lt
  intro bad
  have pos : 0 < 32^P := Nat.pow_pos (by decide)
  have less := Nat.mul_lt_mul_of_pos_right bad pos
  exact (Nat.not_lt.mpr e) (Nat.pow_lt_pow_left less (by decide))

#print axioms observed
#print axioms decode
#print axioms unique
#print axioms smallSupport
end DemandMaskReadout
