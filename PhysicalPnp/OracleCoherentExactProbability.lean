import PhysicalPnp.OracleCoherentExperimentWorlds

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

end
end PhysicalPnp.OracleCoherentExactProbability
