import PhysicalPnp.FixedSearchDotGreedyReaderQuery
import PhysicalPnp.FixedSearchDotPathRate
import PhysicalPnp.FixedSearchDotRadiusPorts

/-! The matching native upper and communication lower determine the
exact limit for this family, with no complexity-theoretic assumption. -/
namespace PhysicalPnp.FixedSearch.DotProfile

open QuantumRawParity (Bits)
open DotGreedyReader (predictor)
open ClockedDescription.Calibration (dataBits)
open private timeout listed from PhysicalPnp.FixedSearchDotPathCover
open private port_cost_le from PhysicalPnp.FixedSearchPortBudget
open private eval_grows from PhysicalPnp.BackgroundAdvice

/-- Through every sufficiently large raw cutoff, the least number of
bits in a description shared by the entire family has leading coefficient four. -/
theorem coefficient_four :
    Filter.Tendsto (fun N : ℕ => (DotPath.least N : ℝ) / ((N+1).size : ℝ)) Filter.atTop (nhds 4) :=
  DotPath.tendsto_all DotGreedyReader.predicts

/-- Every description below any fixed rational slope less than four
misses a satisfiable raw input through every sufficiently large cutoff. -/
theorem global_lower (a b : ℕ) (below : a < 4*b) :
    ∃ N₀, ∀ N≥N₀, ∀ c : Word, b*c.length ≤ a*(N+1).size →
      ∃ x : Word, x.length ≤ N ∧ HistoryCNF.BinarySAT x ∧ ClockedDescription.decode c x = none := by
  obtain ⟨N₀,lower⟩ := DotPath.lower_all a b below
  refine ⟨N₀,fun N large c short => ?_⟩
  by_contra! succeeds
  have covers : DotPath.Covers N c := by
    intro n g l r fits
    cases result : ClockedDescription.decode c (DotSpacer.file g l r) with
    | none => exact (succeeds _ fits (DotSpacer.satisfiable g l r) result).elim
    | some w => exact congrArg some (DotPath.returned g l r result)
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left b (DotPath.least_le N c covers)).trans short)) (lower N large)

/-- One guest can be installed with polynomial time and data budgets
at every cutoff, recovering the whole witness under each admissible fault pattern. -/
def Installed (M : Machine) : Prop := ∃p r : Polynomial ℕ,∀N : ℕ,
    let i := index M
    let u := p.eval N
    i ≤ u ∧ dataBits i u ≤ r.eval N ∧
      ∀(e s : ℕ),e+s ≤ 239 → ∀(bench : PhysicalRace.Bench e s) (n g : ℕ) (a b : Bits n),
        (DotSpacer.file g a b).length ≤ N →
        (PhysicalRace.attemptLog bench i u (DotSpacer.file g a b)).1 = some (List.ofFn (DotWitness.witness a b))

private theorem install (M : Machine) (K : ℕ) (works : DotPath.Predicts M K) : Installed M := by
  let i := index M
  let p : Polynomial ℕ := Polynomial.C i + Polynomial.C K*(2*Polynomial.X+2)^2
  let r := (PhysicalRace.costPolynomial p).comp (Polynomial.X+1)
  have atN (N : ℕ) : p.eval N = timeout M K N := by simp [p,i,timeout]
  refine ⟨p,r,fun N => ?_⟩
  let u := p.eval N
  have eligible : i ≤ u := by rw [show u = timeout M K N from atN N]; exact listed ..
  refine ⟨eligible,?_,fun e s ok bench n g a b short => ?_⟩
  · have cap := (ClockedDescription.Calibration.data_le_image i u).trans
      (ClockedDescription.Calibration.image_le_reference (PhysicalRace.clean 0 0) i u)
    rw [ClockedDescription.Calibration.reference] at cap
    have time : u ≤ p.eval (N+1) := eval_grows p (Nat.le_succ N)
    change dataBits i u ≤ ((PhysicalRace.costPolynomial p).comp (Polynomial.X+1)).eval N
    rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,PhysicalRace.cost_eval]
    exact (cap.trans (port_cost_le eligible time)).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos N)))
  · rw [ClockedDescription.Calibration.answer ok _ _ _ eligible]
    simpa only [u,atN] using DotPath.cover works N n g a b short

theorem installation : Installed predictor := install predictor 8 DotGreedyReader.predicts

end PhysicalPnp.FixedSearch.DotProfile
