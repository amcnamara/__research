import PhysicalPnp.OracleCoherentExperimentWorlds
import PhysicalPnp.OracleCantorCode

/-! Measuring the XOR reply after a single coherent membership query returns
a Bernoulli outcome with the sum of the marked address weights as its Born
probability. The initial amplitudes and measurement are oracle-independent. -/
namespace PhysicalPnp.OracleCoherentExactProbability

open scoped ENNReal
open OraclePhysical (Oracle)
open OracleCoherentExperiment (State Fiber query run Reader)
open QuantumSearchDecision (Measurement probability)
noncomputable section

abbrev Output := lp (fun _ : Word => ℂ) 2

private def block (p : ℝ) : Fiber ℂ :=
  QuantumSearchHybrid.pack fun b => if b then 0 else (Real.sqrt p : ℂ)

private theorem block_sq (p : ℝ) (positive : 0 ≤ p) : ‖block p‖^2 = p := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [block,QuantumSearchHybrid.pack,Fintype.sum_bool,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt positive]

def prepare (p : Word → ℝ) (positive : ∀ w, 0 ≤ p w) (total : HasSum p 1) : State ℂ :=
  ⟨fun w => block (p w), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,block_sq _ (positive _)] using total.summable⟩

theorem amplitude (p : Word → ℝ) (positive : ∀ w, 0 ≤ p w) (total : HasSum p 1)
    (w : Word) (b : Bool) :
    prepare p positive total w b = if b then 0 else (Real.sqrt (p w) : ℂ) := rfl

theorem address_mass (p : Word → ℝ) (positive : ∀ w, 0 ≤ p w) (total : HasSum p 1)
    (w : Word) : ‖prepare p positive total w‖^2 = p w := block_sq _ (positive w)

private theorem norm_sq {H : Type*} [NormedAddCommGroup H] (x : lp (fun _ : Word => H) 2) :
    ‖x‖^2 = ∑' w, ‖x w‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num) x

theorem prepare_norm (p : Word → ℝ) (positive : ∀ w, 0 ≤ p w) (total : HasSum p 1) :
    ‖prepare p positive total‖ = 1 := by
  have sq := norm_sq (prepare p positive total)
  simp only [address_mass,total.tsum_eq] at sq
  nlinarith only [sq,norm_nonneg (prepare p positive total)]

private theorem read_bound (b : Bool) (x : State ℂ) (s : Finset Word) :
    (∑ w ∈ s, ‖x w b‖^(2:ℝ≥0∞).toReal) ≤ ‖x‖^(2:ℝ≥0∞).toReal := by
  apply le_trans _ (lp.sum_rpow_le_norm_rpow (by norm_num) x s)
  apply Finset.sum_le_sum
  intro w _
  exact Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le (x w) b) (by norm_num)

private def takeReply (b : Bool) (x : State ℂ) : Output :=
  ⟨fun w => x w b, memℓp_gen' (read_bound b x)⟩

/-- Keep all amplitudes with the specified reply and discard the other
reply. This is a fixed complex-linear contraction. -/
def observe (b : Bool) : Measurement (State ℂ) Output where
  accept :=
    { toFun := takeReply b
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  contracts x := lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg x) (read_bound b x)

theorem probability_sum (p : Word → ℝ) (positive : ∀ w, 0 ≤ p w) (total : HasSum p 1)
    (a : Oracle) (b : Bool) :
    probability (observe b) (query a (prepare p positive total)) =
      ∑' w : Word, if a w=b then p w else 0 := by
  change ‖takeReply b (query a (prepare p positive total))‖^2 = _
  rw [norm_sq]
  apply tsum_congr
  intro w
  change ‖query a (prepare p positive total) w b‖^2 = _
  rw [OracleCoherentExperiment.query_apply,amplitude]
  cases h : a w <;> cases b <;>
    simp [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (positive w)]

def weightedReader (p : Word → ℝ) (positive : ∀ w, 0 ≤ p w) (total : HasSum p 1) : Reader ℂ :=
  ⟨prepare p positive total,prepare_norm p positive total,fun _ => LinearIsometry.id⟩

theorem one_call (p : Word → ℝ) (positive : ∀ w, 0 ≤ p w) (total : HasSum p 1) (a : Oracle) :
    run (weightedReader p positive total) a 1 = query a (prepare p positive total) := rfl

open OracleCantorCode (index rank weight weights signal)

def mass (w : Word) : ℝ := weight (rank w)

theorem mass_pos (w : Word) : 0 < mass w := OracleCantorCode.weight_pos _

theorem masses : HasSum mass 1 := index.hasSum_iff.mpr weights

def reader : Reader ℂ := weightedReader mass (fun w => (mass_pos w).le) masses

theorem start_mass (w : Word) : ‖reader.start w‖^2 = mass w :=
  address_mass mass (fun q => (mass_pos q).le) masses w

theorem full_support (w : Word) : reader.start w ≠ 0 := by
  intro zero
  have eq := start_mass w
  rw [zero,norm_zero] at eq
  linarith [mass_pos w]

/-- The sole pre-query state has bounded expected address length and
nonzero amplitude at every word. -/
theorem length_budget (a : Oracle) : OracleCoherentExperiment.Limited reader a 1 2 := by
  intro t short s
  obtain rfl : t = 0 := by omega
  change (∑ w ∈ s, (w.length:ℝ)*‖reader.start w‖^2) ≤ 2
  simpa only [start_mass,mass] using OracleCantorCode.mean_bound s

theorem probability_eq_signal (a : Oracle) :
    probability (observe true) (run reader a 1) = signal a := by
  change probability (observe true) (query a (prepare mass (fun q => (mass_pos q).le) masses)) = _
  rw [probability_sum]
  let digit (i : ℕ) := if a (index.symm i) then weight i else 0
  change (∑' w : Word, if a w = true then mass w else 0) = ∑' i : ℕ, digit i
  rw [←index.tsum_eq digit]
  apply tsum_congr
  intro w
  simp only [digit,Equiv.symm_apply_apply]
  rfl

theorem probability_injective :
    Function.Injective (fun a : Oracle => probability (observe true) (run reader a 1)) := by
  intro a b equal
  apply OracleCantorCode.signal_injective
  exact (probability_eq_signal a).symm.trans (equal.trans (probability_eq_signal b))

/-- The exact probability distinguishes the two memories even as the
observable gap decays doubly exponentially with the matched address length. -/
theorem opposite_probabilities (base : Oracle) (B : ℕ) :
    ∃ a b : Oracle, OracleCoherentExperiment.Agrees B a base ∧ OracleCoherentExperiment.Agrees B b base ∧
      PaddedOracle.EqualClasses a ∧ ¬ PaddedOracle.EqualClasses b ∧
      let gap := |probability (observe true) (run reader a 1) - probability (observe true) (run reader b 1)|
      0 < gap ∧ gap ≤ (1/3:ℝ)^(2^(B+1)-1 : ℕ) := by
  obtain ⟨a,b,left,right,collapse,hard,_⟩ := OracleCoherentExperiment.opposite base B
  refine ⟨a,b,left,right,collapse,hard,?_⟩
  dsimp only
  rw [probability_eq_signal,probability_eq_signal]
  refine ⟨abs_pos.mpr (sub_ne_zero.mpr ?_),OracleCantorCode.common_lengths a b B (fun w h =>
    (left w h).trans (right w h).symm)⟩
  intro eq
  exact hard (OracleCantorCode.signal_injective eq ▸ collapse)

/-- Every word contributes its positive mass to the Bernoulli outcome
matching its stored bit. Measuring the reply yields one Boolean sample. -/
theorem probability_at_word (a : Oracle) (w : Word) :
    mass w ≤ probability (observe (a w)) (run reader a 1) := by
  let f (v : Word) := if a v = a w then mass v else 0
  have nonnegative (v : Word) : 0 ≤ f v := by
    unfold f
    split
    · exact (mass_pos _).le
    · exact le_rfl
  have bounded (v : Word) : f v ≤ mass v := by
    unfold f
    split
    · exact le_rfl
    · exact (mass_pos _).le
  have has : Summable f := Summable.of_nonneg_of_le nonnegative bounded masses.summable
  change mass w ≤ probability (observe (a w)) (query a (prepare mass (fun q => (mass_pos q).le) masses))
  rw [probability_sum]
  simpa only [f,if_true] using has.le_tsum w (fun v _ => nonnegative v)

/-- Even memories from opposite relative complexity worlds can both produce
either classical result in this experiment. -/
theorem common_outcomes :
    ∃ a b : Oracle, PaddedOracle.EqualClasses a ∧ ¬ PaddedOracle.EqualClasses b ∧
      ∀ v : Bool, 0 < probability (observe v) (run reader a 1) ∧
                  0 < probability (observe v) (run reader b 1) := by
  let base : Oracle := fun w => decide (w=[])
  obtain ⟨a,b,keepA,keepB,collapse,hard,_⟩ := OracleCoherentExperiment.opposite base 1
  have both (c : Oracle) (keep : OracleCoherentExperiment.Agrees 1 c base) (v : Bool) :
      0 < probability (observe v) (run reader c 1) := by
    have witness : ∃ w : Word, c w = v := by
      cases v with
      | false => exact ⟨[false],keep [false] (by decide)⟩
      | true => exact ⟨[],keep [] (by decide)⟩
    obtain ⟨w,rfl⟩ := witness
    exact (mass_pos w).trans_le (probability_at_word c w)
  exact ⟨a,b,collapse,hard,fun v => ⟨both a keepA v,both b keepB v⟩⟩

end
end PhysicalPnp.OracleCoherentExactProbability
