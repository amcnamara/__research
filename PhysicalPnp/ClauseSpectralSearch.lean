import PhysicalPnp.ClauseViolationMoments
import PhysicalPnp.FilteredEnergyTrace
import PhysicalPnp.WeightedAssignmentSearch
import PhysicalPnp.EqualityChainCut

/-! Search the original clauses for an assignment using polynomially filtered
defect energies. At degree d the apparatus of the calculation is an exact
rational form on d+1 coefficients. A positive trace gives the actual model
and a cut of weight minus two. No physical samples or minimizing states enter
the computation. -/

namespace PhysicalPnp.ClauseSpectralSearch

open LocalReferenceSpin (Formula)
open EqualityChainCut (violations candidate)
open ClauseViolationMoments (Pins)
open RationalNegativeDirection (Vec quad)
open FilteredEnergyTrace (matrix weight)
open scoped Polynomial

/-- Tabulate each unnormalized moment once per set of pins, through order 2d+1. -/
def cached (d : ℕ) (raw : ℕ → ℚ) : ℕ → ℚ :=
  let values := Vector.ofFn (fun i : Fin (2*d+2) => raw i.val)
  fun k => if h : k<2*d+2 then values[k] else 0

def raw (F : Formula n) (pins : Pins n) (k : ℕ) : ℚ :=
  (ClauseViolationMoments.moment F pins k : ℚ)

theorem cached_matrix (d : ℕ) (m : ℕ → ℚ) : matrix d (cached d m) = matrix d m := by
  funext i j
  have low : i.val+j.val < 2*d+2 := by omega
  have high : i.val+j.val+1 < 2*d+2 := by omega
  simp [matrix,cached,low,high]

theorem raw_exact (F : Formula n) (pins : Pins n) :
    raw F pins = FilteredEnergyTrace.moment (violations F) (fun x => decide (WeightedAssignmentSearch.Extends pins x)) := by
  funext k
  simp only [raw,ClauseViolationMoments.moment_eq,Nat.cast_sum,FilteredEnergyTrace.moment]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ClauseViolationMoments.Extends pins x
  · have h' : WeightedAssignmentSearch.Extends pins x := h
    simp [h,h']
  · have h' : ¬WeightedAssignmentSearch.Extends pins x := h
    simp [h,h']

def score (F : Formula n) (d : ℕ) (c : Vec (d+1)) (pins : Pins n) : ℚ :=
  -quad (matrix d (cached d (raw F pins))) c

theorem score_trace (F : Formula n) (d : ℕ) (c : Vec (d+1)) (pins : Pins n) :
    score F d c pins = WeightedAssignmentSearch.trace (fun x => weight c (violations F x)) pins := by
  rw [score,cached_matrix,raw_exact,FilteredEnergyTrace.moment_form]
  simp [WeightedAssignmentSearch.trace]

theorem empty_score (F : Formula n) (d : ℕ) (c : Vec (d+1)) :
    score F d c [] = ∑ x,weight c (violations F x) := by
  simp [score_trace,WeightedAssignmentSearch.trace,WeightedAssignmentSearch.Extends]

def discover (F : Formula n) (d : ℕ) : Option (Vec (d+1)) :=
  FilteredEnergyTrace.filter d (cached d (raw F []))

theorem filter_positive (F : Formula n) (d : ℕ) (c : Vec (d+1)) (hit : discover F d=some c) :
    0 < score F d c [] :=
  neg_pos.mpr (FilteredEnergyTrace.filter_sound d _ c hit)

def witness (F : Formula n) (d : ℕ) : Option (Fin n → Bool) :=
  (discover F d).map fun c => WeightedAssignmentSearch.assignment (score F d c)

theorem sound (F : Formula n) (d : ℕ) (x : Fin n → Bool) (hit : witness F d=some x) :
    F.eval x=true := by
  cases find : discover F d with
  | none => simp [witness,find] at hit
  | some c =>
    have eq : WeightedAssignmentSearch.assignment (score F d c)=x := by simpa [witness,find] using hit
    have positive := WeightedAssignmentSearch.succeeds _ _ (score_trace F d c) (filter_positive F d c find)
    rw [eq] at positive
    apply (EqualityChainCut.zero_violations F x).mp
    by_contra! nonzero
    exact (not_lt_of_ge (FilteredEnergyTrace.weight_nonpos c _ (Nat.pos_of_ne_zero nonzero))) positive

theorem cut (F : Formula n) (d : ℕ) (x : Fin n → Bool) (hit : witness F d=some x) :
    IsingImprovement.weight F (candidate F x) = -2 := by
  rw [EqualityChainCut.candidate_weight,(EqualityChainCut.zero_violations F x).mpr (sound F d x hit)]
  decide

def polynomialScore (F : Formula n) (p : ℚ[X]) : ℚ :=
  ∑ x : Fin n → Bool, (1-(violations F x:ℚ))*(p.eval (violations F x:ℚ))^2

/-- All rational coefficients of degree at most d are searched. Failure
therefore rules out this whole class of positive-trace certificates. -/
theorem recognizes (F : Formula n) (d : ℕ) :
    (∃ x, witness F d=some x) ↔ ∃ p : ℚ[X], p.natDegree≤d ∧ 0<polynomialScore F p := by
  have hit : (∃ x,witness F d=some x) ↔ ∃ c,discover F d=some c := by
    cases h : discover F d <;> simp [witness,h]
  rw [hit,discover,FilteredEnergyTrace.filter_exact]
  constructor
  · rintro ⟨c,negative⟩
    have degree := Polynomial.ofFn_natDegree_lt (by omega : 1≤d+1) c
    refine ⟨Polynomial.ofFn (d+1) c,by omega,?_⟩
    have good : 0<score F d c [] := neg_pos.mpr negative
    rw [empty_score] at good
    simpa only [polynomialScore,FilteredEnergyTrace.polynomial_value,weight] using good
  · rintro ⟨p,small,good⟩
    let c := Polynomial.toFn (d+1) p
    have pos : 0<score F d c [] := by
      simpa only [empty_score,c,weight,FilteredEnergyTrace.coefficient_value p d small,polynomialScore] using good
    exact ⟨c,neg_pos.mp pos⟩

end PhysicalPnp.ClauseSpectralSearch
