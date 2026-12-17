import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.FinCases

namespace SameChoiceOnTwoPolarKernels

/-- A dependency among the three families of equations has its summed
arguments equal. On each kernel the prescribed map is linear. Thus it
suffices to check the overlap. -/
theorem threeFamilies {V : Type*} [AddCommGroup V] (a b : V → Bool)
    (u v w : V) (h : u+w = 0) (j : v+w = 0) (c : -w = w) :
    (a u ^^ b v ^^ (a w ^^ b w)) = false := by
  have g : u = w := (eq_neg_of_add_eq_zero_left h).trans c
  have l : v = w := (eq_neg_of_add_eq_zero_left j).trans c
  rw [g,l]
  cases a w <;> cases b w <;> decide

/-- Multiplying two three-bit inputs by the quadratic map on one
side has polar increment orthogonal to the first input. -/
def detTerms (a b c u v w : Bool) : Bool :=
  (a && ((v && w) ^^ ((b ^^ v) && (c ^^ w)))) ^^
  (b && ((w && u) ^^ ((c ^^ w) && (a ^^ u)))) ^^
  (c && ((u && v) ^^ ((a ^^ u) && (b ^^ v))))

theorem cubic (a b c u v w : Bool) :
    detTerms a b c u v w = (a && b && c) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> decide

def quad (s : Fin 6 → Bool) (a b c : Bool) : Bool :=
  (a && s 0) ^^ (b && s 1) ^^ (c && s 2) ^^
  (a && b && s 3) ^^ (b && c && s 4) ^^ (c && a && s 5)

theorem fails (s : Fin 6 → Bool) :
    ¬ ∀ a b c, quad s a b c = (a && b && c) := by
  intro h
  have e := h true true true
  have a := h true false false
  have b := h false true false
  have c := h false false true
  have ab := h true true false
  have bc := h false true true
  have ac := h true false true
  simp [quad] at a b c
  simp [quad,a,b,c] at ab bc ac
  simp [quad,a,b,c,ab,bc,ac] at e

#print axioms threeFamilies
#print axioms cubic
#print axioms fails
end SameChoiceOnTwoPolarKernels
