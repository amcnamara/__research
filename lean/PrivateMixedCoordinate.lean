import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Cut directions in direct sums and removal of marked components.
The two linear projections only have to agree on surviving generators. -/
namespace PrivateMixedCoordinate
noncomputable section
open Finset Module Submodule

variable {k V G W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup G] [Module k G] [AddCommGroup W] [Module k W]

section
variable {I : Type*} [Fintype I] [DecidableEq G] [FiniteDimensional k V]
variable (a : I → V →ₗ[k] G) (R : Submodule k V) (b : ℕ)

def parts (x : V) := univ.filter fun i => a i x ≠ 0
def little : Set V := {x | x ∈ R ∧ (parts a x).card ≤ b}
def seen : Finset I := by
  classical
  exact univ.filter fun i => ∃ x ∈ little a R b, a i x ≠ 0

theorem budget : (seen a R b).card ≤ b * finrank k R := by
  classical
  obtain ⟨t, ht, hc, he, _⟩ := exists_finset_span_eq_linearIndepOn k (little a R b)
  have hs : span k (little a R b) ≤ R := span_le.mpr fun x hx => hx.1
  have sub : seen a R b ⊆ t.biUnion (parts a) := by
    intro i hi
    obtain ⟨_, x, hx, hne⟩ := mem_filter.mp hi
    by_contra hn
    have ker : span k (little a R b) ≤ LinearMap.ker (a i) := by
      rw [← he]
      apply span_le.mpr
      intro y hy
      change a i y = 0
      by_contra h
      exact hn (mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
    exact hne (ker (subset_span hx))
  calc
    _ ≤ (t.biUnion (parts a)).card := card_le_card sub
    _ ≤ ∑ x ∈ t, (parts a x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ t, b := sum_le_sum fun x hx => (ht hx).2
    _ = b * finrank k (span k (little a R b)) := by simp [hc, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Submodule.finrank_mono hs)
end

theorem descend (L R : Set V) (C : Submodule k W)
    (p : V →ₗ[k] W) (s : V →ₗ[k] V) (t : W →ₗ[k] W)
    (transport : ∀ v ∈ L ∪ R, t (p v) = p (s v))
    (left : ∀ v ∈ L, p (s v) ∈ C)
    (right : ∀ v ∈ R, p (v - s v) ∈ C) :
    span k (p '' L) ⊓ span k (p '' R) ≤ C := by
  have l : span k (p '' L) ≤ C.comap t := by
    apply span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change t (p v) ∈ C
    rw [transport v (.inl hv)]
    exact left v hv
  have r : span k (p '' R) ≤ C.comap (LinearMap.id - t) := by
    apply span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change p v - t (p v) ∈ C
    rw [transport v (.inr hv), ← map_sub]
    exact right v hv
  intro x hx
  have h : x - t x ∈ C := r hx.2
  have h' : t x ∈ C := l hx.1
  simpa using C.add_mem h h'

theorem glue (f : V →ₗ[k] W) (L R C : Submodule k V) (cl : C ≤ L) (cr : C ≤ R)
    (li : ∀ x ∈ L, f x = 0 → x = 0) (ri : ∀ x ∈ R, f x = 0 → x = 0)
    (cross : L.map f ⊓ R.map f ≤ C.map f) (x : V) (hx : x ∈ L ⊔ R)
    (hz : f x = 0) : x = 0 := by
  obtain ⟨y, hy, z, hzr, rfl⟩ := mem_sup.mp hx
  rw [map_add] at hz
  have he : f (-z) = f y := by rw [map_neg, ← eq_neg_of_add_eq_zero_left hz]
  obtain ⟨u, hu, eu⟩ := cross (show f y ∈ L.map f ⊓ R.map f from
    ⟨⟨y, hy, rfl⟩, ⟨-z, R.neg_mem hzr, he⟩⟩)
  have ey := li (y-u) (L.sub_mem hy (cl hu)) (by rw [map_sub, eu, sub_self])
  have ez := ri (u+z) (R.add_mem (cr hu) hzr) (by rw [map_add, eu, hz])
  rwa [sub_eq_zero.mp ey]

#print axioms budget
#print axioms descend
#print axioms glue

end
end PrivateMixedCoordinate
