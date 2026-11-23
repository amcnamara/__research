import PhysicalPnp.ParityGuardFormula

/-! Minima also project correctly for unsatisfiable formulas. The signed
public offset has a polynomial magnitude on the same declared input sizes. -/
namespace PhysicalPnp.ParityGuardFormula

open LocalReferenceSpin (Formula)
open ClauseWalshTemplate (coefficient)
open EqualityChainCut (violations)

theorem lower (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (v : Fin (n+1)→Bool) :
    8*(violations F (Fin.tail v):ℤ)≤value F v := by
  rw [←signed_exact F narrow,representation F narrow]
  exact ParityGuard.dominates ..

theorem minimum_iff (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (v : Fin (n+1)→Bool) :
    (∀u,value F v≤value F u) ↔ v 0=true ∧ ∀x,violations F (Fin.tail v)≤violations F x := by
  constructor
  · intro best
    have on : v 0=true := by
      cases h : v 0
      · have eta := Fin.cons_self_tail v
        rw [h] at eta
        have gap := inactive F narrow (Fin.tail v)
        rw [eta] at gap
        have clean := best (Fin.cons true (Fin.tail v))
        rw [active F narrow] at clean
        omega
      · rfl
    refine ⟨on,fun x=>?_⟩
    have ref := best (Fin.cons true x)
    rw [active F narrow] at ref
    have floor := lower F narrow v
    omega
  · rintro ⟨on,best⟩ u
    rw [representation F narrow v,on,ParityGuard.active,signed_exact F narrow]
    have floor := lower F narrow u
    have compare := best (Fin.tail u)
    omega

theorem offset_bound (F : Formula n) (narrow : ∀ c∈F,c.length≤3) :
    |offset F|≤(bound F:ℤ)+(↑(1+4*(n+1)^3*(bound F+1):ℕ):ℤ) := by
  let c := coefficients F
  let R := bound F
  have hc : ∀i,|c i|≤(R:ℤ) := bounded F narrow
  let H := ParityGuard.guardCoefficient (Index n) R
  have single : H≤∑e,ParityGuard.weight c R e :=
    Finset.single_le_sum (fun e _=>(ParityGuard.weight_pos c R hc e).le)
      (Finset.mem_univ (ParityGuard.guard : ParityGuard.Cell (Index n)))
  have positive : 0≤H := (ParityGuard.weight_pos c R hc ParityGuard.guard).le
  have mass : (↑(∑e,magnitude F e):ℤ)≤(↑(1+4*(n+1)^3*(R+1):ℕ):ℤ) := by
    exact_mod_cast (magnitude_budget F narrow).2
  change (↑(∑e,ParityGuard.magnitude c R e):ℤ)≤_ at mass
  simp only [Nat.cast_sum,ParityGuard.cast_magnitude c R hc] at mass
  have coefficientSize : |coefficient F ∅|≤(R:ℤ) := by
    simpa [R,bound] using ClauseWalshTemplate.coefficient_bound F narrow ∅
  obtain ⟨lo,hi⟩ := abs_le.mp coefficientSize
  change |coefficient F ∅+H-(∑e,ParityGuard.weight c R e)|≤(R:ℤ)+(↑(1+4*(n+1)^3*(R+1):ℕ):ℤ)
  rw [abs_le]
  constructor <;> omega

end PhysicalPnp.ParityGuardFormula
