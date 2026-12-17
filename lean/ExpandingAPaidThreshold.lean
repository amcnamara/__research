import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/- Each local integer can be arbitrary, missing just its own row.
   The cost of the equality expansion is linear in the bit length. -/
namespace PaidThreshold
open Finset

variable {I : Type*} [Fintype I]

def above (z : ℤ) : ℤ := if 0 ≤ z then 1 else 0

def eq (z c : ℤ) : ℤ := if z = c then 1 else 0

def top (a : I → ℤ) (j : ℕ) : ℤ := ∑ i, (a i / (2 : ℤ) ^ j)

def hit (p lo hi : ℤ) : ℤ :=
  ∑ x ∈ Icc 0 p, ∑ y ∈ Icc (-p) (-1), eq lo x * eq hi y

theorem step (p lo hi : ℤ) (hl : 2 * hi ≤ lo) (hu : lo ≤ 2 * hi + p) :
    above lo - above hi = hit p lo hi := by
  have eval : hit p lo hi =
      if 0 ≤ lo ∧ lo ≤ p then (if -p ≤ hi ∧ hi ≤ -1 then 1 else 0) else 0 := by
    simp [hit, eq, ← mul_sum, ← sum_mul]
    split_ifs <;> rfl
  rw [eval]
  unfold above
  split_ifs <;> omega

theorem limits (a : I → ℤ) (j : ℕ) :
    2 * top a (j + 1) ≤ top a j ∧
      top a j ≤ 2 * top a (j + 1) + Fintype.card I := by
  have law (i : I) : a i / (2 : ℤ) ^ (j+1) = (a i / (2 : ℤ) ^ j) / 2 := by
    have h (k : ℤ) : k ≤ a i / (2 : ℤ) ^ (j + 1) ↔ k ≤ a i / (2 : ℤ) ^ j / 2 := by
      rw [Int.le_ediv_iff_mul_le (by positivity : 0 < (2 : ℤ) ^ (j + 1)),
        Int.le_ediv_iff_mul_le (by decide : 0 < (2 : ℤ)),
        Int.le_ediv_iff_mul_le (by positivity : 0 < (2 : ℤ) ^ j), pow_succ', mul_assoc]
    exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
  unfold top
  simp only [law, mul_sum]
  constructor
  · exact sum_le_sum fun i _ => by omega
  · have aux : ∀ i, a i / (2 : ℤ) ^ j ≤ 2 * (a i / (2 : ℤ) ^ j / 2) + 1 :=
      fun i => by omega
    simpa [sum_add_distrib] using (sum_le_sum (s := univ) fun i _ => aux i)

theorem threshold (a : I → ℤ) (L : ℕ) (ha : ∀ i, a i < (2 : ℤ) ^ L) :
    above (∑ i, a i) = eq (top a L) 0 +
       ∑ j ∈ range L, hit (Fintype.card I) (top a j) (top a (j + 1)) := by
  have hx : top a L ≤ 0 := sum_nonpos fun i _ => by
    have hf : a i / (2 : ℤ) ^ L < 1 :=
      (Int.ediv_lt_iff_lt_mul (by positivity : 0 < (2 : ℤ) ^ L)).mpr (by simpa using ha i)
    omega
  have hy : above (top a L) = eq (top a L) 0 := by
    unfold above eq
    split_ifs <;> omega
  have sub (j : ℕ) : hit (Fintype.card I) (top a j) (top a (j+1)) =
      above (top a j) - above (top a (j+1)) :=
    (step _ _ _ (limits a j).1 (limits a j).2).symm
  simp_rw [sub]
  rw [sum_range_sub' (fun j => above (top a j)), hy]
  simp [top]

/-- An equality is an average of products of local characters.
    The displayed identity is scaled by the group size. -/
theorem equalityCharacters {K : Type*} [Field K] {ζ : K} {q : ℕ}
    (hζ : IsPrimitiveRoot ζ q) (hne : ζ ≠ 0) (a : I → ℤ) (c : ℤ)
    (hsize : ((∑ i, a i) - c).natAbs < q) :
    ∑ j ∈ range q, ((ζ ^ (-c)) ^ j * ∏ i, (ζ ^ (a i)) ^ j) =
      (q : K) * (eq (∑ i, a i) c : K) := by
  classical
  have fac (s : Finset I) : ∏ i ∈ s, ζ ^ (a i) = ζ ^ (∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ hne]
  have congr (j : ℕ) : (ζ ^ (-c)) ^ j * ∏ i, (ζ ^ a i) ^ j =
      (ζ ^ ((∑ i, a i) - c)) ^ j := by
    rw [prod_pow, fac, ← mul_pow, ← zpow_add₀ hne, add_comm, ← sub_eq_add_neg]
  simp_rw [congr]
  by_cases h : (∑ i, a i) = c
  · simp [h, eq]
  · have nz : ζ ^ ((∑ i, a i) - c) ≠ 1 := by
      intro he
      exact h (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        ((hζ.zpow_eq_one_iff_dvd _).mp he) (by simpa using hsize)))
    have pow : (ζ ^ ((∑ i, a i) - c)) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hζ.zpow_eq_one, one_zpow]
    have hg := geom_sum_mul (ζ ^ ((∑ i, a i) - c)) q
    rw [pow, sub_self] at hg
    simpa [eq, h] using (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr nz)

#print axioms equalityCharacters
#print axioms threshold
end PaidThreshold
