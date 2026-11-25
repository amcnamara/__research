import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-! Exact finite-field point counts, with the single point at infinity.
For an odd cubic in a field where −1 is a nonsquare, the character sum
vanishes by pairing each abscissa with its negative. -/
namespace PhysicalPnp.SplitCubicTrace

section Count

variable {K : Type*} [CommRing K] [Fintype K] [DecidableEq K]

def points (f : K → K) : ℕ := 1 + ∑ x : K,(Finset.univ.filter (fun y : K => y^2=f x)).card

def trace (f : K → K) : ℤ := (Fintype.card K:ℤ)+1-points f

end Count

def cubic {R : Type*} [CommRing R] (a b c x : R) := (x-a)*(x-b)*(x-c)

def legendre {R : Type*} [CommRing R] (parameter x : R) := cubic 0 1 parameter x

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem trace_eq_character (f : K → K) (odd : ringChar K ≠ 2) :
    trace f = -(∑ x : K,quadraticChar K (f x)) := by
  have fiber (x : K) : ((Finset.univ.filter (fun y : K => y^2=f x)).card:ℤ) =
      quadraticChar K (f x)+1 := by
    simpa only [Set.toFinset_setOf] using quadraticChar_card_sqrts odd (f x)
  simp only [trace,points,Nat.cast_add,Nat.cast_one,Nat.cast_sum,fiber,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  ring

theorem trace_zero_of_odd (f : K → K) (odd : ringChar K ≠ 2) (negOne : ¬IsSquare (-1:K))
    (flip : ∀ x,f (-x) = -f x) : trace f=0 := by
  rw [trace_eq_character f odd]
  have opposite (x : K) : quadraticChar K (f (-x)) = -quadraticChar K (f x) := by
    rw [flip,←neg_one_mul (f x),map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr negOne,neg_one_mul]
  have h := Equiv.sum_comp (Equiv.neg K) (fun x => quadraticChar K (f x))
  simp only [Equiv.neg_apply,opposite,Finset.sum_neg_distrib] at h
  omega

theorem legendre_minus_one (p : ℕ) [Fact p.Prime] (three : p%4=3) :
    trace (legendre (-1:ZMod p))=0 := by
  apply trace_zero_of_odd
  · rw [ZMod.ringChar_zmod_n]; omega
  · exact fun h => ZMod.exists_sq_eq_neg_one_iff.mp h three
  · intro x; simp only [legendre,cubic]; ring

/-- At the same admissible prime, both zero and nonzero traces occur. -/
theorem samples_seven :
    points (legendre (-1:ZMod 7))=8 ∧ trace (legendre (-1:ZMod 7))=0 ∧
    points (legendre (3:ZMod 7))=4 ∧ trace (legendre (3:ZMod 7))=4 := by decide

end PhysicalPnp.SplitCubicTrace
