import PhysicalPnp.WiringTripleRouting
import Mathlib.Algebra.Star.Basic

/-! A projection assigned to a wire represents one binary measurement outcome.
Every exact-one row must resolve the identity. Complementing a projection
and adjoining zero or one preserve the projective constraint. -/
namespace PhysicalPnp.WiringProjective

open SharingCircle (Triple)

def IsProjection {A : Type*} [Mul A] [Star A] (x : A) := x*x=x ∧ star x=x

def BoardModel {A : Type*} [Ring A] [StarRing A] (F : List (Triple V)) (v : V→A) :=
  (∀s,IsProjection (v s)) ∧ ∀t∈F,v t.a+v t.b+v t.c=1

theorem zero {A : Type*} [Ring A] [StarRing A] : IsProjection (0:A) := by simp [IsProjection]
theorem one {A : Type*} [Ring A] [StarRing A] : IsProjection (1:A) := by simp [IsProjection]

theorem complement {A : Type*} [Ring A] [StarRing A] {x : A} (h : IsProjection x) :
    IsProjection (1-x) := by
  constructor
  · simp [sub_mul,mul_sub,h.1]
  · simp [h.2]

end PhysicalPnp.WiringProjective
