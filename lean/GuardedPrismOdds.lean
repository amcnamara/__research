import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace GuardedPrismOdds

/-- Equalities of two independently replicated masses retain a residue. -/
theorem forced_residue {a b c d Z D m K k : ℕ} (hZ : Z ≠ 0) (hD : D ≠ 0)
    (hK : K ≠ 0) (h0 : a < 2*k*b) (hc : 2*k*d < c)
    (ha : a ≠ 0)
    (same : a*(2*k*b-a)*Z^m = K*c*(c-2*k*d)*D^m) :
    (padicValNat 2 (a*(2*k*b-a))) % m =
    (padicValNat 2 K + padicValNat 2 (c*(c-2*k*d))) % m := by
  have hL : a * (2*k*b-a) ≠ 0 := mul_ne_zero ha (by omega)
  have hR : c * (c-2*k*d) ≠ 0 := mul_ne_zero (by omega) (by omega)
  rw [mul_assoc K c] at same
  have h := congrArg (padicValNat 2) same
  rw [padicValNat.mul hL (pow_ne_zero _ hZ),
      padicValNat.mul (mul_ne_zero hK hR) (pow_ne_zero _ hD),
      padicValNat.mul hK hR, padicValNat.pow _ hD, padicValNat.pow _ hZ] at h
  simpa using congrArg (fun x : ℕ => x % m) h

/-- The pinned valuations for both switch budgets reject every possible ratio. -/
theorem excluded {e w m : ℕ} (h : (e = 654117 ∧ m = 40) ∨ (e = 654112 ∧ m = 35))
    (hl : 6 ≤ w) (hu : w ≤ 9) : (e + w) % m ≠ 0 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

def vacant (a c Z D m K : ℕ) := a*a*Z^m + K*c*c*D^m

def hit (a b c d Z D m K : ℕ) := 2*(a*b*Z^m + K*c*d*D^m)

/-- Arithmetic assumptions concern the two fixed trees and the fixed tail,
    independent of the signal counts Z and D. -/
theorem neither {a b c d Z D m K : ℕ} (hZ : Z ≠ 0) (hD : D ≠ 0)
    (hK : K ≠ 0) (hab : a < 2*b) (hba : b < a)
    (hcd : 2*8*d < c) (hdc : c < 2*9*d)
    (hbudget : (padicValNat 2 K = 654117 ∧ m = 40) ∨ (padicValNat 2 K = 654112 ∧ m = 35))
    (htrees : ∀ k : ℕ, 1 ≤ k → k ≤ 8 →
       padicValNat 2 (a*(2*k*b-a)) = 0 ∧
       6 ≤ padicValNat 2 (c*(c-2*k*d)) ∧ padicValNat 2 (c*(c-2*k*d)) ≤ 9) :
    ¬ (vacant a c Z D m K ∣ hit a b c d Z D m K ∨
       hit a b c d Z D m K ∣ vacant a c Z D m K) := by
  let A := vacant a c Z D m K
  let B := hit a b c d Z D m K
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hz : 0 < Z := by omega
  have hd : 0 < D := by omega
  have hp : 0 < K := by omega
  have hA : 0 < A := by unfold A vacant; positivity
  have hB : 0 < B := by unfold B hit; positivity
  have small : B < 2*A := by
    unfold B A hit vacant
    have h1 := Nat.mul_lt_mul_of_pos_right hba (show 0 < a*Z^m by positivity)
    have h2 := Nat.mul_lt_mul_of_pos_right (show d < c by omega)
      (show 0 < K*c*D^m by positivity)
    nlinarith only [h1,h2]
  have large : A < 9*B := by
    unfold B A hit vacant
    have h1 := Nat.mul_lt_mul_of_pos_right (show a < 18*b by omega)
      (show 0 < a*Z^m by positivity)
    have h2 := Nat.mul_lt_mul_of_pos_right hdc (show 0 < K*c*D^m by positivity)
    nlinarith only [h1,h2]
  intro h
  obtain ⟨k,hk⟩ : ∃ k : ℕ, A = k*B := by
    change (A ∣ B ∨ B ∣ A) at h
    rcases h with ⟨k,hk⟩|⟨k,hk⟩
    · have : k = 1 := by
        by_contra hn
        rcases (show k = 0 ∨ 2 ≤ k by omega) with rfl|hhi
        · simp [hk] at hB
        · nlinarith only [hk,small,Nat.mul_le_mul_left A hhi]
      exact ⟨1,by simpa [this] using hk.symm⟩
    · exact ⟨k,by rw [hk,mul_comm]⟩
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp [hk] at hA)
  have hk8 : k ≤ 8 := by
    by_contra hn
    have hle := Nat.mul_le_mul_right B (show 9 ≤ k by omega)
    omega
  have h0 : a < 2*k*b := by nlinarith only [hab, Nat.mul_le_mul_right b hk1]
  have hc' : 2*k*d < c := by nlinarith only [hcd, Nat.mul_le_mul_right d hk8]
  have same : a*(2*k*b-a)*Z^m = K*c*(c-2*k*d)*D^m := by
    unfold A B vacant hit at hk
    zify [h0.le,hc'.le] at hk ⊢
    linarith only [hk]
  have hres := forced_residue hZ hD hK h0 hc' ha.ne' same
  obtain ⟨e,l,u⟩ := htrees k hk1 hk8
  exact excluded hbudget l u (by simpa [e] using hres.symm)

#print axioms forced_residue
#print axioms excluded
#print axioms neither

end GuardedPrismOdds
