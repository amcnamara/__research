import PhysicalPnp.ClauseSpectralPenalty
import Mathlib.Algebra.Polynomial.Roots

/-! The zero-penalty criterion is exact at precisely the degree equal to the
number of distinct occupied defect energies strictly above one. The set of
energies occurs in this characterization of the test, not in its input. -/

namespace PhysicalPnp.ClauseSpectralSupport

open LocalReferenceSpin (Formula)
open EqualityChainCut (violations)
open RationalNegativeDirection (Vec quad)
open FilteredEnergyTrace (value)
open ClauseSpectralCompleteness (annihilator Covers)
open ClauseSpectralPenalty (penalty)
open Polynomial
open scoped Polynomial

def levels (F : Formula n) : Finset ℕ :=
  (Finset.univ.image (violations F)).filter (fun u => 1<u)

@[simp] theorem mem_levels (F : Formula n) (r : ℕ) :
    r∈levels F ↔ (∃ x, violations F x=r) ∧ 1<r := by simp [levels]

theorem covers (F : Formula n) : Covers F (levels F) :=
  fun x h => (mem_levels F _).mpr ⟨⟨x,rfl⟩,h⟩

theorem above (F : Formula n) (r : ℕ) (hr : r∈levels F) : 1<r := ((mem_levels F _).mp hr).2

theorem faithful (F : Formula n) (d : ℕ) (c : Vec (d+1)) (one : c 0=1)
    (penaltyZero : quad (penalty F d) c=0) : (levels F).card≤d := by
  let p := Polynomial.ofFn (d+1) c
  have nz : p ≠ 0 := by
    intro bad
    have unit : p.eval 0=1 := by
      simpa only [p,Nat.cast_zero,ClauseSpectralPenalty.at_origin,one] using
        FilteredEnergyTrace.polynomial_value c 0
    simp [bad] at unit
  let intoRat : ℕ ↪ ℚ := ⟨Nat.cast,Nat.cast_injective⟩
  have subset : (levels F).map intoRat ⊆ p.roots.toFinset := by
    intro q member
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨⟨x,hx⟩,large⟩ := (mem_levels F _).mp hr
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots nz).mpr
    change p.eval (r:ℚ)=0
    rw [show p.eval (r:ℚ)=value c r from FilteredEnergyTrace.polynomial_value c r,←hx]
    exact (ClauseSpectralPenalty.zero_iff F d c).mp penaltyZero x (hx ▸ large)
  calc
    (levels F).card = ((levels F).map intoRat).card := (Finset.card_map _).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card subset
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' _
    _ ≤ d := Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) c)

theorem possible (F : Formula n) (d : ℕ) (small : (levels F).card≤d) :
    ∃ c : Vec (d+1), c 0=1 ∧ quad (penalty F d) c=0 := by
  let a := annihilator (levels F)
  let p := C (a.eval 0)⁻¹ * a
  have nz : a.eval 0 ≠ 0 := ClauseSpectralCompleteness.nonzero_at_zero _ (above F)
  have degree : p.natDegree≤d := calc
    _ ≤ (C (a.eval 0)⁻¹).natDegree + a.natDegree := Polynomial.natDegree_mul_le
    _ ≤ d := by simpa [a,ClauseSpectralCompleteness.degree] using small
  let c := Polynomial.toFn (d+1) p
  have ev (r) : value c r=p.eval (r:ℚ) := FilteredEnergyTrace.coefficient_value p d degree r
  refine ⟨c,?_,(ClauseSpectralPenalty.zero_iff F d c).mpr ?_⟩
  · rw [← ClauseSpectralPenalty.at_origin d c,ev]
    simp [p,nz]
  · intro x high
    rw [ev]
    simp [p,a,ClauseSpectralCompleteness.at_level _ _ (covers F x high)]

end PhysicalPnp.ClauseSpectralSupport
