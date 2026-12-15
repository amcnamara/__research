import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Querying all small moduli suffices for sparse columns. The locations of
the distinct positives need not have an effective enumerator. The proof
uses all moduli, so no prime density theorem is needed.
-/
namespace PaddedColumn
open Finset

theorem middle (m : ℕ) : 2 ^ m ≤ Nat.centralBinom m := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply le_of_mul_le_mul_left _ (Nat.succ_pos m)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ', ← mul_assoc, mul_comm (m+1) 2]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) ih

theorem all_factors (P m : ℕ) (hP : 0 < P) (hm : 0 < m)
    (hits : ∀ d, 0 < d → d ≤ 2*m → d ∣ P) : 2^m ≤ P := by
  apply (middle m).trans
  apply Nat.le_of_dvd hP
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.centralBinom_ne_zero m) hP.ne']
  intro p hp
  apply (hp.pow_dvd_iff_le_factorization hP.ne').mp
  apply hits _ (pow_pos hp.pos _)
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Nat.pow_factorization_choose_le (by omega)

def gap (x y : ℕ) := y - x + (x - y)

theorem gap_dvd {d x y : ℕ} (h : x ≡ y [MOD d]) : d ∣ gap x y := by
  unfold gap
  rcases le_total x y with hxy | hyx
  · rw [Nat.sub_eq_zero_of_le hxy, add_zero]
    exact (Nat.modEq_iff_dvd' hxy).mp h
  · rw [Nat.sub_eq_zero_of_le hyx, zero_add]
    exact (Nat.modEq_iff_dvd' hyx).mp h.symm

/-- Every nonmember has some separating small modulus. -/
theorem residues {N B x : ℕ} {S : Finset ℕ} (hx : x < 2^N)
    (short : ∀ y ∈ S, y < 2^N) (sparse : S.card ≤ B) :
    x ∈ S ↔ ∀ d : ℕ, 0 < d → d ≤ 2*(N*B+1) → ∃ y ∈ S, x ≡ y [MOD d] := by
  constructor
  · exact fun h _ _ _ => ⟨x,h,Nat.ModEq.refl _⟩
  intro hits
  by_contra hn
  let P := ∏ y ∈ S, gap x y
  have hp : 0 < P := prod_pos fun y hy => by
    have ne : y ≠ x := fun e => hn (e ▸ hy)
    unfold gap
    omega
  have upper : P ≤ 2^(N*B) := by
    calc
      _ ≤ ∏ _ ∈ S, (2:ℕ)^N := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro y hy
        have := short y hy
        unfold gap
        omega
      _ = 2^(N*S.card) := by rw [prod_const,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ sparse)
  have low : 2^(N*B+1) ≤ P := by
    apply all_factors P _ hp (by omega)
    intro d hd le
    obtain ⟨y,hy,e⟩ := hits d hd le
    exact (gap_dvd e).trans (dvd_prod_of_mem (gap x) hy)
  exact not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (N*B)))
    (low.trans upper)

end PaddedColumn

#print axioms PaddedColumn.residues
