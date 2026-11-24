import PhysicalPnp.ClauseFrontierRestriction
import PhysicalPnp.IsingLocalHierarchy

/-! No polynomial-size list of auxiliary-free CNFs can encode parity exactly
on the selected cuts, with arbitrary row width and arbitrary joins. We use
a deliberately elementary bound; sharper depth-three bounds are known. -/
namespace PhysicalPnp.ClauseFrontier

open Std.Sat
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

/-- Count one record per alternative and one per row, before charging any literal. -/
def headers (fs : List (CNF α)) := fs.length + fs.flatten.length

private theorem ratio_dominates (a b C d : ℕ) (positive : 0 < b) (larger : b < a) :
    ∀ᶠ m : ℕ in Filter.atTop, C*m^d*b^m < a^m := by
  have pos : 0 < (b : ℝ) := by exact_mod_cast positive
  have gt : (1 : ℝ) < (a : ℝ)/b := (one_lt_div pos).mpr (by exact_mod_cast larger)
  have lim := tendsto_pow_const_div_const_pow_of_one_lt d gt
  have small := lim.eventually (Iio_mem_nhds (show (0:ℝ)<1/((C:ℝ)+1) by positivity))
  filter_upwards [small] with m hm
  change (m:ℝ)^d / ((a:ℝ)/b)^m < 1 / ((C:ℝ)+1) at hm
  have prod := (div_lt_div_iff₀ (pow_pos (zero_lt_one.trans gt) m) (by positivity : 0<(C:ℝ)+1)).mp hm
  have bound : (C:ℝ)*(m:ℝ)^d < ((a:ℝ)/b)^m := by nlinarith [show 0≤(m:ℝ)^d by positivity]
  rw [div_pow] at bound
  exact_mod_cast (lt_div_iff₀ (pow_pos pos m)).mp bound

def arity (k m : ℕ) := k*m*(m+k)^2

/-- The exponent and coefficient of the proposed memory budget are fixed
before choosing the input. The cover itself need not have a uniform compiler. -/
theorem exceeds_scale (k C d : ℕ) (degree : d < k) :
    ∃ start : ℕ, ∀ m ≥ start, ∀ fs : List (CNF (Grid (k*m) ((m+k)^2))),
      ∀ test : (Grid (k*m) ((m+k)^2) → Bool) → Bool, (∀ x i, test (flip i x) = !test x) →
      (∀ x, fs.any (CNF.eval x) = test x) → C*m^d < headers fs := by
  have positive : 0 < k := by omega
  have two : 1 < 2^k := Nat.one_lt_two_pow positive.ne'
  have gap : 0 < 2^k-1 := by omega
  obtain ⟨N,large⟩ := Filter.eventually_atTop.mp (pow_dominates C d)
  obtain ⟨M,race⟩ := Filter.eventually_atTop.mp (ratio_dominates (2^k) (2^k-1) (2*C) d gap (by omega))
  refine ⟨max N M + C + 1,?_⟩
  intro m hm fs test toggle eq
  have pm : 0 < m := by omega
  by_contra! small
  have rows : fs.flatten.length ≤ C*m^d := (Nat.le_add_left ..).trans small
  have branches : fs.length ≤ C*m^d := (Nat.le_add_right ..).trans small
  have narrow : fs.flatten.length < (m+k)^k := calc
    _ ≤ C*m^d := rows
    _ < m*m^d := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos pm)
    _ = m^(d+1) := by rw [pow_succ,Nat.mul_comm]
    _ ≤ m^k := Nat.pow_le_pow_right pm degree
    _ ≤ (m+k)^k := Nat.pow_le_pow_left (by omega) k
  have grid : fs.flatten.length * (m+k)^k < ((m+k)^2)^k := by
    have strict := Nat.mul_lt_mul_of_pos_right narrow (Nat.pow_pos (show 0 < m+k by omega) (n:=k))
    simpa only [pow_two,mul_pow] using strict
  have wide : fs.flatten.length < 2^(m+k-k) := by
    rw [Nat.add_sub_cancel]
    exact rows.trans_lt (large m (by omega))
  have cover := unrestricted_capacity fs (m+k) positive pm (Nat.pow_pos (by omega)) grid wide test toggle eq
  have cap := (Nat.mul_le_mul_right ((2^k-1)^m) (Nat.mul_le_mul_left 2 branches))
  have impossible := cover.trans cap
  rw [pow_mul] at impossible
  have strict := race m (by omega)
  rw [Nat.mul_assoc 2 C] at strict
  omega

end PhysicalPnp.ClauseFrontier
