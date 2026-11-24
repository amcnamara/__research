import PhysicalPnp.ClauseSpectralThermal
import PhysicalPnp.ClauseWalshBounds

/-! Conditional first energy moments on at most k pinned variables determine
the entire energy function of any CNF of width at most k. This includes
arbitrary signed clauses, duplicates and tautologies. The argument works
on all assignments and recovers the SAT decision for paired files without
supplying a preparation or a polynomial-time minimization algorithm. -/
namespace PhysicalPnp.ClauseThermalPinTomography

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open EqualityChainCut (violations)
open ClauseViolationMoments (Pins Extends prepare)
open ClauseSpectralSearch (raw)
open ClauseSpectralThermal (partition euler)
open scoped Polynomial

def WidthAtMost (F : Formula n) (k : ℕ) := ∀c∈F,c.length≤k

/-- The unnormalized first moment has the same known normalizer for both
files, the number of assignments extending the supplied pins. -/
def SameReadings (F G : Formula n) (k : ℕ) := ∀p : Pins n,p.length≤k → raw F p 1=raw G p 1

private theorem first (F : Formula n) (p : Pins n) :
    raw F p 1=∑x : Fin n→Bool,if Extends p x then (violations F x:ℚ) else 0 := by
  simp [raw,ClauseViolationMoments.moment_eq,Nat.cast_ite]

private theorem row_zero (F G : Formula n) (h : SameReadings F G k) (c : CNF.Clause (Fin n))
    (hc : c.length≤k) : (∑x : Fin n→Bool,if c.eval x then 0 else (violations F x:ℚ)-violations G x)=0 := by
  let p := (prepare [] c).1
  have same := h p (by simpa [p,ClauseViolationMoments.prepare_length] using hc)
  have point (x : Fin n→Bool) : Extends p x ↔ c.eval x=false := by
    rw [show p=(prepare [] c).1 from rfl,ClauseViolationMoments.extends_prepare]
    simp [Extends]
  rw [first,first] at same
  apply Eq.trans _ (sub_eq_zero.mpr same)
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases b : c.eval x <;> simp [point,b]

private theorem weighted_zero (D : (Fin n→Bool)→ℚ) (A : Formula n)
    (nullRows : ∀c∈A,(∑x : Fin n→Bool,if c.eval x then 0 else D x)=0) :
    (∑x : Fin n→Bool,D x*(violations A x:ℚ))=0 := by
  induction A with
  | nil=>simp [violations]
  | cons c cs ih=>
    have tail := ih (fun d hd=>nullRows d (List.mem_cons_of_mem _ hd))
    have head := nullRows c List.mem_cons_self
    have term (x : Fin n→Bool) : D x*(violations (c::cs) x:ℚ)=
        (if c.eval x then 0 else D x)+D x*(violations cs x:ℚ) := by
      cases v : c.eval x <;> simp [violations,List.filter_cons,v]
      ring
    simp_rw [term]
    rw [Finset.sum_add_distrib,head,tail,add_zero]

theorem complete (F G : Formula n) (fw : WidthAtMost F k) (gw : WidthAtMost G k) :
    SameReadings F G k ↔ ∀x,violations F x=violations G x := by
  constructor
  · intro seen
    let D := fun x : Fin n→Bool=>(violations F x:ℚ)-violations G x
    have f := weighted_zero D F (fun c hc=>row_zero F G seen c (fw c hc))
    have g := weighted_zero D G (fun c hc=>row_zero F G seen c (gw c hc))
    have term (x : Fin n→Bool) : D x^2=D x*(violations F x:ℚ)-D x*(violations G x:ℚ) := by dsimp [D]; ring
    have zero : (∑x,D x^2)=0 := by simp_rw [term]; rw [Finset.sum_sub_distrib,f,g,sub_zero]
    intro x
    have small := Finset.single_le_sum (s:=Finset.univ) (f:=fun y=>D y^2)
      (fun y _=>sq_nonneg (D y)) (Finset.mem_univ x)
    rw [zero] at small
    have same : (violations F x:ℚ)=violations G x := by dsimp [D] at small; nlinarith
    exact_mod_cast same
  · intro every p _
    simp only [first,every]

theorem from_derivatives (F G : Formula n) (fw : WidthAtMost F k) (gw : WidthAtMost G k)
    (same : ∀p : Pins n,p.length≤k → (euler (partition F p)).eval 1=(euler (partition G p)).eval 1) :
    ∀x,F.eval x=G.eval x := by
  have seen : SameReadings F G k := by
    intro p hp
    rw [←ClauseSpectralThermal.read F p 1,←ClauseSpectralThermal.read G p 1]
    exact same p hp
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [←EqualityChainCut.zero_violations F x,←EqualityChainCut.zero_violations G x,(complete F G fw gw).mp seen x]

end PhysicalPnp.ClauseThermalPinTomography
