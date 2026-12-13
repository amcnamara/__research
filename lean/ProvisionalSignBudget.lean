import Std

/- Integer envelopes for the one-mark and adjacent-layer disclosure estimates.
   The note rescales by the half-size and takes ceilings before applying this lemma. -/

namespace ProvisionalSignBudget

structure Envelope where
  first : Nat → Nat
  second : Nat → Nat
  zeroFirst : first 0 = 0
  zeroSecond : second 0 = 0
  stepFirst : ∀ i, first (i+1) ≤ first i + 1
  stepSecond : ∀ i, second (i+1) ≤ second i + 2 * first i + 1

theorem prefix_bounds (x : Envelope) (t : Nat) :
    x.first t ≤ t ∧ x.second t ≤ t*t := by
  induction t with
  | zero => simp [x.zeroFirst, x.zeroSecond]
  | succ t ih =>
    have h := x.stepFirst t
    have g := x.stepSecond t
    constructor
    · omega
    · rw [Nat.succ_mul, Nat.mul_succ]
      omega

theorem single_space (x : Envelope) (t : Nat) :
    2*(x.second t + x.first t*x.first t) ≤ 4*(t*t) := by
  obtain ⟨h, g⟩ := prefix_bounds x t
  have h2 := Nat.mul_le_mul h h
  omega

theorem classical_record (enhanced difference : Envelope) (t : Nat) :
    4*(difference.second t + enhanced.second t + enhanced.first t*enhanced.first t)
      ≤ 12*(t*t) := by
  have e := single_space enhanced t
  have g := (prefix_bounds difference t).2
  omega

/-- Falling factorial at integral layer sizes. -/
def fall (n : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => fall n t * (n-t)

/-- The scaled top harmonic eigenvalue for k and k+1 at 2k+1 sites is at least one. -/
theorem harmonic_mass (k t : Nat) (ok : t ≤ k) :
    fall (2*k+1) (2*t) ≤ 4^t * fall k t * fall (k+1) t := by
  induction t with
  | zero => simp [fall]
  | succ t ih =>
    have prev := ih (by omega)
    have one : 2*k+1-2*t ≤ 2*(k+1-t) := by omega
    have two : 2*k+1-(2*t+1) ≤ 2*(k-t) := by omega
    rw [Nat.mul_succ, fall, fall, fall, fall, Nat.pow_succ]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul prev one) two)
    apply Nat.le_of_eq
    rw [show 4 = 2*2 from rfl, Nat.mul_pow]
    ac_rfl

#print axioms prefix_bounds
#print axioms single_space
#print axioms classical_record
#print axioms harmonic_mass
end ProvisionalSignBudget
