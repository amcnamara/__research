import PhysicalPnp.OracleCoherentExperiment
import PhysicalPnp.PaddedOracleBarrier
import PhysicalPnp.QuantumCausalPerturbation
import PhysicalPnp.QuantumSearchDecision

/-! The cutoff can be chosen before constructing either memory or choosing
the workspace dimension. An experiment uses the same preparation, evolution
and measurement in both worlds. Precision is absolute probability error. -/
namespace PhysicalPnp.OracleCoherentExperiment

open OraclePhysical (Oracle)
open QuantumCausalCircuit (End)
open QuantumCausalPerturbation (score score_lipschitz)
open QuantumSearchDecision (Measurement probability)
noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem compare (r : Reader K) (base a b : Oracle) (B T : ℕ) (E : ℝ)
    (left : Agrees B a base) (right : Agrees B b base) (limited : Limited r base T E) :
    ‖run r a T - run r b T‖ ≤ 4*T*Real.sqrt (E/(B+1:ℝ)) := by
  have first := hybrid r base a B T E left limited
  have second := hybrid r base b B T E right limited
  have tri := norm_sub_le_norm_sub_add_norm_sub (run r a T) (run r base T) (run r b T)
  rw [norm_sub_rev (run r base T) (run r b T)] at tri
  linarith

/-- The score of a centered contracting binary observable is
`(1+Re⟪v,Av⟫)/2` on a normalized final state. -/
def reading (r : Reader K) (m : End (State K)) (a : Oracle) (T : ℕ) : ℝ :=
  score m (run r a T)

theorem reading_gap (r : Reader K) (m : End (State K)) (contracts : ∀x, ‖m x‖ ≤ ‖x‖)
    (base a b : Oracle) (B T : ℕ) (E : ℝ) (left : Agrees B a base)
    (right : Agrees B b base) (limited : Limited r base T E) :
    |reading r m a T - reading r m b T| ≤ 4*T*Real.sqrt (E/(B+1:ℝ)) :=
  (score_lipschitz m contracts _ _ (normalized r a T) (normalized r b T)).trans
    (compare r base a b B T E left right limited)

/-- This form takes a Born acceptance operator directly. -/
theorem born_gap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (r : Reader K) (m : Measurement (State K) H) (base a b : Oracle) (B T : ℕ)
    (E : ℝ) (left : Agrees B a base) (right : Agrees B b base) (limited : Limited r base T E) :
    |probability m (run r a T) - probability m (run r b T)| ≤ 8*T*Real.sqrt (E/(B+1:ℝ)) := by
  let x := run r a T
  let y := run r b T
  have dx := (m.contracts x).trans_eq (normalized r a T)
  have dy := (m.contracts y).trans_eq (normalized r b T)
  have change := (abs_norm_sub_norm_le (m.accept x) (m.accept y))
  rw [← map_sub] at change
  have diff := change.trans (m.contracts (x-y))
  have fact : ‖m.accept x‖^2 - ‖m.accept y‖^2 =
      (‖m.accept x‖ - ‖m.accept y‖) * (‖m.accept x‖ + ‖m.accept y‖) := by ring
  change |‖m.accept x‖^2 - ‖m.accept y‖^2| ≤ _
  rw [fact, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ ‖x-y‖ * 2 := mul_le_mul diff (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)
    _ ≤ (4*T*Real.sqrt (E/(B+1:ℝ))) * 2 :=
      mul_le_mul_of_nonneg_right (compare r base a b B T E left right limited) (by norm_num)
    _ = _ := by ring

/-- A common cutoff for all experiments with the given time and expected
address length. The strict tolerance comes from the first omitted length. -/
def cutoff (T : ℕ) (E ε : ℝ) : ℕ := ⌈16 * (T:ℝ)^2 * E / ε^2⌉₊

theorem cutoff_bound (T : ℕ) (E ε : ℝ) (nonneg : 0 ≤ E) (tolerance : 0 < ε) :
    4*T*Real.sqrt (E / (cutoff T E ε + 1 : ℝ)) < ε := by
  let B := cutoff T E ε
  have denom : 0 < (B:ℝ)+1 := by positivity
  have pos : 0 < ε^2 := sq_pos_of_pos tolerance
  have leB : 16*(T:ℝ)^2*E / ε^2 ≤ B := Nat.le_ceil _
  have lt : 16*(T:ℝ)^2*E / ε^2 < (B:ℝ)+1 := by linarith
  have sq : 16*(T:ℝ)^2*E / ((B:ℝ)+1) < ε^2 := by
    apply (div_lt_iff₀ denom).mpr
    simpa only [mul_comm (ε^2)] using (div_lt_iff₀ pos).mp lt
  change 4*(T:ℝ)*Real.sqrt (E/((B:ℝ)+1)) < ε
  have sq' : (4*(T:ℝ)*Real.sqrt (E/((B:ℝ)+1)))^2 < ε^2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg nonneg denom.le)]
    convert sq using 1
    ring
  nlinarith

/-- The separating alternative can also be chosen to have at most one mark
at every length beyond the common prefix. -/
theorem opposite (base : Oracle) (B : ℕ) :
    ∃ a b : Oracle, Agrees B a base ∧ Agrees B b base ∧ PaddedOracle.EqualClasses a ∧
      ¬PaddedOracle.EqualClasses b ∧ OraclePhysical.SparseAbove B b := by
  obtain ⟨a,keepA,collapse⟩ := PaddedOracle.collapse_extending B base
  obtain ⟨b,keepB,sparse,np,hard⟩ := OraclePhysical.Native.separation_any_prefix B base
  exact ⟨a,b,keepA,keepB,collapse,fun eq => hard ((eq _).mpr np),sparse⟩

/-- A fixed pair works simultaneously for every reader satisfying the common
budgets, whatever its workspace or its fixed oracle-independent evolution. -/
theorem common_experiments (base : Oracle) (T : ℕ) (E ε : ℝ)
    (nonneg : 0 ≤ E) (tolerance : 0 < ε) :
    ∃ a b : Oracle, Agrees (cutoff T E ε) a base ∧ Agrees (cutoff T E ε) b base ∧
      PaddedOracle.EqualClasses a ∧ ¬PaddedOracle.EqualClasses b ∧
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (r : Reader H)
        (m : End (State H)), (∀x, ‖m x‖ ≤ ‖x‖) → ∀ t ≤ T, Limited r base t E →
          |reading r m a t - reading r m b t| < ε := by
  let B := cutoff T E ε
  obtain ⟨a,b,left,right,collapse,hard,_⟩ := opposite base B
  refine ⟨a,b,left,right,collapse,hard,?_⟩
  intro H _ _ r m contracts t short budget
  apply (reading_gap r m contracts base a b B t E left right budget).trans_lt
  apply lt_of_le_of_lt _ (cutoff_bound T E ε nonneg tolerance)
  gcongr

structure Experiment (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  reader : Reader K
  queries : ℕ
  observe : End (State K)
  contracts : ∀x, ‖observe x‖ ≤ ‖x‖

/-- Each member may have its own workspace, circuit, query count, observable
and length budget. Both continuations are chosen once for the entire family. -/
theorem finite_family {I : Type*} [Fintype I] (H : I → Type*) [∀i, NormedAddCommGroup (H i)]
    [∀i, InnerProductSpace ℂ (H i)] (p : ∀ i, Experiment (H i)) (base : Oracle) (E : I → ℝ)
    (bounded : ∀ i, Limited (p i).reader base (p i).queries (E i)) (ε : ℝ) (tolerance : 0 < ε) :
    ∃ a b : Oracle, PaddedOracle.EqualClasses a ∧ ¬PaddedOracle.EqualClasses b ∧
      ∀ i, |reading (p i).reader (p i).observe a (p i).queries -
        reading (p i).reader (p i).observe b (p i).queries| < ε := by
  classical
  let T := Finset.univ.sup fun i => (p i).queries
  let M := ∑ i, |E i|
  have pos : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg (E i)
  obtain ⟨a,b,_,_,collapse,hard,same⟩ := common_experiments base T M ε pos tolerance
  refine ⟨a,b,collapse,hard,fun i => ?_⟩
  apply same (H i) (p i).reader (p i).observe (p i).contracts (p i).queries
    (Finset.le_sup (f := fun j => (p j).queries) (Finset.mem_univ i))
  intro t short s
  apply (bounded i t short s).trans
  exact (le_abs_self (E i)).trans (Finset.single_le_sum (fun j _ => abs_nonneg (E j))
    (Finset.mem_univ i))

end
end PhysicalPnp.OracleCoherentExperiment
