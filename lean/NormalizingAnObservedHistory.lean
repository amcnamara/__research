import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Nat.Prime.Basic

/-! A path observed in a real law may require a signed combination
of several integral evaluations, even before matching the kernels. -/
namespace NormalizingAnObservedHistory
variable {I : Type}

theorem bezout (m : I → ℤ)
    (live : ∀ p : ℕ, p.Prime → ∃ i, ¬ (p : ℤ) ∣ m i) :
    ∃ c : I →₀ ℤ, ∑ i ∈ c.support, c i * m i = 1 := by
  let J : Ideal ℤ := Ideal.span (Set.range m)
  obtain ⟨g,hg⟩ := Submodule.IsPrincipal.principal J
  have common (i : I) : g ∣ m i := by
    apply Ideal.mem_span_singleton.mp
    change m i ∈ Submodule.span ℤ {g}
    rw [← hg]
    exact Ideal.subset_span (Set.mem_range_self i)
  have unit : IsUnit g := by
    apply Int.isUnit_iff_natAbs_eq.mpr
    by_contra bad
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd bad
    obtain ⟨i,ne⟩ := live p hp
    have pg : (p : ℤ) ∣ g := Int.natAbs_dvd_natAbs.mp (by simpa using d)
    exact ne (dvd_trans pg (common i))
  have one : 1 ∈ J := by
    rw [hg]
    exact Ideal.mem_span_singleton.mpr unit.dvd
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp one
  exact ⟨c,by simpa [Finsupp.sum] using hc⟩

variable {E : Type}

def cut (c : I →₀ ℤ) (Z : I → (E → ℤ) → ℤ) (P f : E → ℤ) : ℤ :=
  ∑ i ∈ c.support, c i * Z i (P*f)

theorem anchor (Z : I → (E → ℤ) → ℤ) (P H : E → ℤ) (inc : P*H=P)
    (live : ∀ p : ℕ, p.Prime → ∃ i, ¬ (p : ℤ) ∣ Z i P) :
    ∃ c : I →₀ ℤ, cut c Z P 1 = 1 ∧ ∀ f, cut c Z P (H*f) = cut c Z P f := by
  obtain ⟨c,hc⟩ := bezout (fun i => Z i P) live
  exact ⟨c,by simpa [cut] using hc,fun f => by simp [cut,← mul_assoc,inc]⟩

#print axioms bezout
#print axioms anchor
end NormalizingAnObservedHistory
