import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

/- Work over F₂. The old coordinates are given by the support s.
   The additional Boolean coordinate indicates translation by v. -/
namespace SharedNonlinearActivationParity

open Finset

variable {I : Type} [LinearOrder I]

def mixed (c : ZMod 2) (a : I → ZMod 2) (b : I → I → ZMod 2)
    (s : Finset I) : ZMod 2 :=
  c + ∑ i ∈ s, (a i + ∑ j ∈ s, if i < j then b i j else 0)

theorem testQuadratic (c : ZMod 2) (a : I → ZMod 2) (b : I → I → ZMod 2)
    (one : ∀ i, mixed c a b {i} = c)
    (two : ∀ i j, i < j → mixed c a b {i,j} = c) :
    ∀ s, mixed c a b s = c := by
  have vanishes (i : I) : a i = 0 := by
    simpa [mixed] using one i
  have vanishPair (i j : I) (lt : i < j) : b i j = 0 := by
    simpa [mixed, ne_of_lt lt, lt, not_lt.mpr lt.le, vanishes] using two i j lt
  intro s
  have entry (i j : I) : (if i < j then b i j else (0 : ZMod 2)) = 0 := by
    split
    · exact vanishPair i j ‹i < j›
    · rfl
  simp [mixed, entry, vanishes]

/-- A derivative of the restricted cubic has no terms above the second
    degree. Testing its values at the origin, singletons and pairs keeps
    the enlarged reading affine, allowing a nonzero new slope. -/
theorem extendReading (f : Finset I → Bool → ZMod 2)
    (offset slope : ZMod 2) (old a : I → ZMod 2) (b : I → I → ZMod 2)
    (known : ∀ s, f s false = offset + ∑ i ∈ s, old i)
    (deriv : ∀ s, f s true - f s false = mixed slope a b s)
    (one : ∀ i, f {i} true - f {i} false = slope)
    (two : ∀ i j, i < j → f {i,j} true - f {i,j} false = slope) :
    ∀ s t, f s t = offset + (∑ i ∈ s, old i) + if t then slope else 0 := by
  have h := testQuadratic slope a b
    (fun i => (deriv {i}).symm.trans (one i))
    (fun i j lt => (deriv {i,j}).symm.trans (two i j lt))
  intro s t
  rw [← known]
  cases t
  · simp
  · have step := sub_eq_iff_eq_add.mp ((deriv s).trans (h s))
    simpa [add_comm] using step

#print axioms testQuadratic
#print axioms extendReading
end SharedNonlinearActivationParity
