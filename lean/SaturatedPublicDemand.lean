import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- For B given by dI+2A and an independent transversal x, the three
   hypotheses on scalar products count degree and occupied vertices. -/
namespace SaturatedPublicDemand

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ u v, B u v = B v u)

include symm in
theorem saturated (e x : V) (t : ℝ)
    (all : B e e = 9*t) (cross : B x e = 3*t) (occ : B x x = t) :
    B ((3:ℝ) • x - e) ((3:ℝ) • x - e) = 0 := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, symm e x, all, cross, occ]
  ring

include symm in
theorem kernel (psd : ∀ v, 0 ≤ B v v) (e x : V) (t : ℝ)
    (all : B e e = 9*t) (cross : B x e = 3*t) (occ : B x x = t) (y : V) :
    B y ((3:ℝ) • x - e) = 0 := by
  let p := (3:ℝ) • x - e
  have hp : B p p = 0 := saturated B symm e x t all cross occ
  change B y p = 0
  by_contra hn
  let z := (B y y + 1) / B y p
  have hz : z * B y p = B y y + 1 := div_mul_cancel₀ _ hn
  have h := psd (y - z • p)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hp, symm p y, mul_zero, sub_zero, hz] at h
  linarith [psd y]

include symm in
theorem excludes (pd : ∀ v, v ≠ 0 → 0 < B v v) (e x : V) (t : ℝ)
    (all : B e e = 9*t) (cross : B x e = 3*t) (occ : B x x = t)
    (nonconstant : (3:ℝ) • x ≠ e) : False := by
  have h := pd _ (sub_ne_zero.mpr nonconstant)
  rw [saturated B symm e x t all cross occ] at h
  exact (lt_irrefl _) h

#print axioms saturated
#print axioms kernel
#print axioms excludes

end SaturatedPublicDemand
