import PhysicalPnp.QuantumSearchDecision

/-! A common pure side state for each matched yes/no pair.
Any dimension-d quantum memory, including nonorthogonal preparations,
obeys the same four-fifths decision bound as d classical records. -/

namespace PhysicalPnp.QuantumSearchDecision

open QuantumSearchHybrid (State Reader run distance)
open QuantumSearchRegister (Device Memory reader mode mode_norm)
open private gap from PhysicalPnp.QuantumSearchDecision

noncomputable section
variable {A X K H : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup H] [NormedSpace ℂ H]

private def free (steps : ℕ→State X K →ₗᵢ[ℂ] State X K) : ℕ→Module.End ℂ (State X K)
  | 0 => LinearMap.id
  | t+1 => (steps t).toLinearMap.comp (free steps t)

private theorem free_run (r : Reader X K) (t : ℕ) : free r.step t r.start=run r none t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [free,run,ih]

private def difference (d : Device A X K) (t : ℕ) (i : X) : Memory A→ₗ[ℂ] State X K :=
  QuantumSearchRegister.finalState d t i - (free d.steps t).comp d.load.toLinearMap

omit [DecidableEq A] in
private theorem eq_run (d : Device A X K) (z : Memory A) (unit : ‖z‖=1) (t : ℕ) (i : X) :
    difference d t i z=run (reader d z unit) (some i) t-run (reader d z unit) none t := by
  exact congrArg₂ (·-·) (QuantumSearchRegister.final_eq d z unit t i) (free_run (reader d z unit) t)

theorem reference_budget (d : Device A X K) (z : X→Memory A) (unit : ∀i,‖z i‖=1) (t : ℕ) :
    (∑i,distance (reader d (z i) (unit i)) t i^2)≤4*(Fintype.card A:ℝ)*(t:ℝ)^2 := by
  have each (i : X) : ‖difference d t i (z i)‖^2≤∑a,‖difference d t i (mode a)‖^2 := by
    have expand := congrArg (fun y=>difference d t i y) (QuantumSearchRegister.expand (z i))
    simp only [map_sum,map_smul] at expand
    rw [←expand]
    exact QuantumSearchRegister.combination (z i) (unit i) _
  calc
    _ = ∑i,‖difference d t i (z i)‖^2 := Finset.sum_congr rfl (fun i _=>by rw [eq_run d _ (unit i),distance])
    _ ≤ ∑i : X,∑a : A,‖difference d t i (mode a)‖^2 := Finset.sum_le_sum (fun i _=>each i)
    _ = ∑a : A,∑i : X,‖difference d t i (mode a)‖^2 := Finset.sum_comm
    _ ≤ ∑_ : A,4*(t:ℝ)^2 := Finset.sum_le_sum (fun a _=>by
      simpa only [eq_run d _ (mode_norm a),distance] using squared_hybrid (reader d (mode a) (mode_norm a)) t)
    _ = _ := by simp; ring

theorem register (d : Device A X K) (z : X→Memory A) (unit : ∀i,‖z i‖=1)
    (m : Measurement (State X K) H) (t : ℕ)
    (yes : ∀i,4/5≤probability m (run (reader d (z i) (unit i)) (some i) t))
    (no : ∀i,probability m (run (reader d (z i) (unit i)) none t)≤1/5) :
    (Fintype.card X:ℝ)≤20*Fintype.card A*(t:ℝ)^2 := by
  have bound : (∑_ : X,(1/5:ℝ))≤4*(Fintype.card A:ℝ)*(t:ℝ)^2 := calc
    _ ≤ ∑i,distance (reader d (z i) (unit i)) t i^2 := Finset.sum_le_sum (fun i _=>gap _ _ _ (yes i) (no i))
    _ ≤ _ := reference_budget d z unit t
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  linarith

end
end PhysicalPnp.QuantumSearchDecision
