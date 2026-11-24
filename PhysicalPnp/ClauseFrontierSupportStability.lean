import PhysicalPnp.ClauseFrontierSupportExperiment
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

/-! The ideal observable is exactly the support of the calculated density.
On the calibrated files no continuous scalar postprocessing of the visible
population alone can attain the quarter-gap precision at all sizes. -/
namespace PhysicalPnp.ClauseFrontierSupportReadout.Occupancy

open Std.Sat
open scoped BigOperators
open private spelled written from PhysicalPnp.FixedSearchLast

theorem joint_positive (F : CNF (Fin n)) : (joint F).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro s
  dsimp only [Pi.zero_apply]
  split <;> positivity

theorem joint_trace (F : CNF (Fin n)) : (joint F).trace = 1 := by
  calc
    _ = (marginal F).trace := by
      simp only [Matrix.trace,Matrix.diag,marginal,Fintype.sum_prod_type]
    _ = 1 := marginal_trace F

theorem nonempty_iff (F : CNF (Fin n)) (b : Bool) :
    (fiber F b).Nonempty ↔ reachable (spelled F) b := by
  rw [reachable_iff]
  have same : BinarySATRaw.meaning (spelled F) = F.relabel Fin.val := by
    have parsed := BinarySATRaw.parse_code (spelled F)
    rw [written,HistoryCNF.parse_serialize,Option.some.injEq] at parsed
    exact parsed.symm
  constructor
  · rintro ⟨x,hit⟩
    have good := (Finset.mem_filter.mp hit).2
    rw [live_eq,Bool.or_eq_true] at good
    exact good.imp_right (fun ok => ⟨numeric x,(numeric_eval F x).trans ok⟩)
  · rintro (rfl|⟨a,ha⟩)
    · exact ⟨fun _ => false,by simp [fiber,live_eq]⟩
    · rw [same,CNF.eval_relabel] at ha
      exact ⟨a ∘ Fin.val,by simp [fiber,live_eq,ha]⟩

theorem occupied (F : CNF (Fin n)) (b : Bool) :
    0 < marginal F b b ↔ reachable (spelled F) b := by
  rw [marginal_diag,Matrix.diagonal_apply_eq,←nonempty_iff,←Finset.card_pos]
  have den : 0 < (population F : ℝ) := by exact_mod_cast population_pos F
  rw [lt_div_iff₀ den,zero_mul,Nat.cast_pos]

theorem support_of_marginal (F : CNF (Fin n)) :
    Matrix.diagonal (fun b => if 0 < marginal F b b then (1:ℚ) else 0) = projector (spelled F) := by
  classical
  apply congrArg Matrix.diagonal
  funext b
  by_cases pos : 0 < marginal F b b
  · simp [pos,(occupied F b).mp pos]
  · have absent : ¬reachable (spelled F) b := fun h => pos ((occupied F b).mpr h)
    simp [pos,absent]

open ClauseFrontierSupportCopies (rare rare_mem)

theorem rare_tends_zero : Filter.Tendsto (fun n : ℕ => rare n) Filter.atTop (nhds (0:ℝ)) := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 0 (r:=2) (by norm_num)
  apply squeeze_zero (fun n => (rare_mem n).1) (fun n => ?_) (by simpa using lim : Filter.Tendsto (fun n : ℕ => 1/(2:ℝ)^n) _ _)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem no_continuous_readout (read : ℝ → ℝ) (continuous : ContinuousAt read 0)
    (low : |read 0-1/2| < 1/4) :
    ¬∀ n, |read (rare (n+1))-1| < 1/4 := by
  intro allYes
  have below : read 0 < 3/4 := by linarith [(abs_lt.mp low).2]
  have next : Filter.Tendsto (fun n : ℕ => rare (n+1)) Filter.atTop (nhds 0) :=
    rare_tends_zero.comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨n,small⟩ := ((continuous.tendsto.comp next).eventually (Iio_mem_nhds below)).exists
  change read (rare (n+1)) < 3/4 at small
  linarith [(abs_lt.mp (allYes n)).1]

/-- Any gain bound for a given pair must be large when population is rare.
The reader is allowed to change with the input size. -/
theorem required_gain (h : ℕ) (read : ℝ → ℝ) (ε K : ℝ)
    (no : |read 0-1/2| ≤ ε) (yes : |read (rare h)-1| ≤ ε)
    (stable : |read (rare h)-read 0| ≤ K*rare h) :
    (1/2-2*ε)*((2:ℝ)^h+1) ≤ K := by
  have gap : 1/2-2*ε ≤ K*rare h := by
    linarith [(abs_le.mp no).2,(abs_le.mp yes).1,le_abs_self (read (rare h)-read 0)]
  rw [rare,mul_one_div] at gap
  exact (le_div_iff₀ (by positivity)).mp gap

end PhysicalPnp.ClauseFrontierSupportReadout.Occupancy
