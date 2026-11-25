import PhysicalPnp.WiringGroundMeanFamily

/-! An exact degree-two test on the same growing pair used for the
measurement ambiguity. Six unchanged rows suffice to derive a constant
from the three Boolean identities at sites 1, 4 and 8. -/
namespace PhysicalPnp.WiringGroundQuadraticTest

open WiringGroundMean (stations core copy)
open SharingCircle (rot)
open WiringNinePhase (Affine)

def defect {R : Type*} [CommRing R] (v : R) := v*(v-1)

theorem forms {R : Type*} [CommRing R] (j : ℕ) (x : Fin (stations j)→R)
    (ok : Affine R (rot _) (copy j false) x) :
    x (core j 4)=1-2*x (core j 1) ∧ x (core j 8)=4*x (core j 1)-1 := by
  let v := x ∘ core j
  have row (i : Fin 12) (inside : i.val+1<12) :
      v i+v (rot 12 i)+v (WiringProbeExchange.wiring false i)=1 := by
    simpa only [v,Function.comp_apply,WiringGroundMean.core_step j i inside,WiringGroundMean.copy_core]
      using ok (core j i)
  have r0 : v 0+v 1+v 2=1 := row 0 (by decide)
  have r2 : v 2+v 3+v 0=1 := row 2 (by decide)
  have r3 : v 3+v 4+v 1=1 := row 3 (by decide)
  have r4 : v 4+v 5+v 6=1 := row 4 (by decide)
  have r5 : v 5+v 6+v 9=1 := row 5 (by decide)
  have r8 : v 8+v 9+v 4=1 := row 8 (by decide)
  change v 4=1-2*v 1 ∧ v 8=4*v 1-1
  constructor
  · linear_combination r3+r0-r2
  · linear_combination r8-r5+r4-2*(r3+r0-r2)

theorem certificate {R : Type*} [CommRing R] (j : ℕ) (x : Fin (stations j)→R)
    (ok : Affine R (rot _) (copy j false) x) :
    defect (x (core j 8))-2*defect (x (core j 4))-8*defect (x (core j 1))=2 := by
  obtain ⟨a,b⟩ := forms j x ok
  rw [a,b]
  unfold defect
  ring

/-- After imposing the linear rows, even an additive evaluator of Boolean
identities fails on this pair. Positivity or multiplicativity is unnecessary. -/
theorem no_moments {R : Type*} [CommRing R] (j : ℕ) (x : Fin (stations j)→R)
    (ok : Affine R (rot _) (copy j false) x) (E : R →+ ℚ) (unit_ : E 1=1)
    (square : ∀i,E (defect (x i))=0) : False := by
  have eqn : defect (x (core j 8))-(2:ℕ) • defect (x (core j 4))-
      (8:ℕ) • defect (x (core j 1))=(2:ℕ) • (1:R) := by
    simpa only [nsmul_eq_mul,Nat.cast_ofNat,mul_one] using certificate j x ok
  have clash := congrArg E eqn
  simp only [map_sub,map_nsmul,square,unit_,smul_zero,sub_zero] at clash
  norm_num at clash

theorem yes_moments (j : ℕ) : ∃ x : Fin (stations j)→ℚ,
    Affine ℚ (rot _) (copy j true) x ∧ ∀i,defect (x i)=0 := by
  let v := WiringGroundMean.witness j true
  refine ⟨fun i => (v i:ℚ),?_,?_⟩
  · intro i
    change (v i:ℚ)+(v (rot _ i):ℚ)+(v (copy j true i):ℚ)=1
    have h : v i+v (rot _ i)+v (copy j true i)=1 := WiringGroundMean.witness_rows j true i
    exact_mod_cast h
  · intro i
    rcases WiringGroundMean.positive_levels j i with h|h <;>
      simp [defect,v,h]

end PhysicalPnp.WiringGroundQuadraticTest
