import PhysicalPnp.QuantumSearchPulse
import PhysicalPnp.QuantumSearchDecision

/-! A marked and empty candidate test share the advice, loader, public pulse
schedule, controls and accepting measurement. A dimension-d advice register
can enhance the aggregate squared pulse budget by at most a factor d. -/
namespace PhysicalPnp.QuantumSearchPulse

open QuantumSearchHybrid (State)
open QuantumSearchRegister (Device Memory mode mode_norm)
open QuantumSearchDecision (Measurement probability)
open private gap from PhysicalPnp.QuantumSearchDecision

noncomputable section
variable {A X K H : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup H] [NormedSpace ℂ H]

def finalState (d : Device A X K) (θ : ℕ→ℝ) (mark : X→Bool) (t : ℕ) : Memory A →ₗᵢ[ℂ] State X K :=
  (run d.steps θ mark t).comp d.load

def difference (d : Device A X K) (θ : ℕ→ℝ) (t : ℕ) (i : X) : Memory A→ₗ[ℂ]State X K :=
  (finalState d θ (single i) t).toLinearMap-(finalState d θ empty t).toLinearMap

def basisBudget (d : Device A X K) (θ : ℕ→ℝ) (t : ℕ) (i : X) : ℝ :=
  ∑a,‖difference d θ t i (mode a)‖^2

theorem contribution (d : Device A X K) (θ : ℕ→ℝ) (t : ℕ) (i : X) (z : Memory A) (unit : ‖z‖=1) :
    ‖difference d θ t i z‖^2≤basisBudget d θ t i := by
  have expand := congrArg (difference d θ t i) (QuantumSearchRegister.expand z)
  simp only [map_sum,map_smul] at expand
  rw [←expand]
  exact QuantumSearchRegister.combination z unit _

theorem reference_budget (d : Device A X K) (θ : ℕ→ℝ) (t : ℕ) :
    (∑i,basisBudget d θ t i)≤(Fintype.card A:ℝ)*chordCost θ t^2 := by
  unfold basisBudget
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑_ : A,chordCost θ t^2 := Finset.sum_le_sum (fun a _=>
      squared_hybrid d.steps θ t (d.load (mode a)) ((d.load.norm_map _).trans (mode_norm a)))
    _ = _ := by simp

theorem register (d : Device A X K) (θ : ℕ→ℝ) (t : ℕ) (m : Measurement (State X K) H)
    (z : X→Memory A) (unit : ∀i,‖z i‖=1)
    (yes : ∀i,4/5≤probability m (finalState d θ (single i) t (z i)))
    (no : ∀i,probability m (finalState d θ empty t (z i))≤1/5) :
    (Fintype.card X:ℝ)≤5*Fintype.card A*chordCost θ t^2 := by
  have h : (∑_ : X,(1/5:ℝ))≤(Fintype.card A:ℝ)*chordCost θ t^2 := calc
    _ ≤ ∑i,basisBudget d θ t i := Finset.sum_le_sum (fun i _=>
      (gap m _ _ (yes i) (no i)).trans (contribution d θ t i (z i) (unit i)))
    _ ≤ _ := reference_budget d θ t
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  linarith

theorem action_bound {N D : ℕ} (θ : ℕ→ℝ) (t : ℕ) (chords : (N:ℝ)≤5*D*chordCost θ t^2) :
    (N:ℝ)≤5*D*action θ t^2 :=
  chords.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (chordCost_nonneg ..) (chordCost_le_action ..) 2) (by positivity))

theorem sqrt_action {N D : ℕ} (θ : ℕ→ℝ) (t : ℕ) (dim : 0<D)
    (bound : (N:ℝ)≤5*D*action θ t^2) : Real.sqrt ((N:ℝ)/(5*D))≤action θ t := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨action_nonneg ..,(div_le_iff₀ (by positivity : (0:ℝ)<5*D)).mpr ?_⟩
  linarith

end
end PhysicalPnp.QuantumSearchPulse
