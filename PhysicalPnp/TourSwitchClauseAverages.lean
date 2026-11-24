import PhysicalPnp.TourSwitchClauseSpectrum
import PhysicalPnp.PermutationCycleGapCongr
import PhysicalPnp.PermutationCycleGapUpper

/-! Each accepting sector has exactly the same gap as the public clock of
the same dimension. The uniform average of the sector gaps therefore
weights that calibrated signal by the exact fraction of satisfying controls. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Std.Sat PermutationCycleGap

noncomputable def calibration (F : CNF (Fin n)) := gap (finRotate (states (slots F) F.length))
def models (F : CNF (Fin n)) := Finset.univ.filter (fun a=>F.eval a=true)
noncomputable def averageGap (F : CNF (Fin n)) : ℝ := (∑a,settingGap F a)/(2:ℝ)^n

theorem calibrated (F : CNF (Fin n)) (a : Fin n→Bool) :
    settingGap F a=(if F.eval a then calibration F else 0) := by
  cases ok : F.eval a with
  | false => exact gap_off F a ok
  | true =>
    exact cycle_gap_eq _ _ ((full_cycle_iff F a).2 ok) (TourSwitchSAT.rotation_cycle _) (by simp [site_card])

theorem calibrated_bounds (F : CNF (Fin n)) :
    1/(states (slots F) F.length : ℝ)^2≤calibration F ∧
    calibration F≤4*(Real.pi/(states (slots F) F.length : ℝ))^2 := by
  let d:=states (slots F) F.length
  have size : 2≤Fintype.card (Fin d) := by simpa using site_count_two F
  simpa only [calibration,Fintype.card_fin,d] using And.intro
    (connected_gap _ (TourSwitchSAT.rotation_cycle d) size) (gap_upper _ (TourSwitchSAT.rotation_cycle d) size)

theorem peak_calibration (F : CNF (Fin n)) (on : ∃a,F.eval a=true) : peak F=calibration F := by
  obtain ⟨a,ok⟩:=on
  apply le_antisymm
  · apply Finset.sup'_le
    intro b _
    rw [calibrated]
    split
    · rfl
    · exact (by positivity : 0≤1/(states (slots F) F.length : ℝ)^2).trans (calibrated_bounds F).1
  · have hit := Finset.le_sup' (settingGap F) (Finset.mem_univ a)
    simpa only [calibrated F a,ok,ite_true] using hit

theorem average_count (F : CNF (Fin n)) : averageGap F=calibration F*(models F).card/(2:ℝ)^n := by
  unfold averageGap
  simp_rw [calibrated]
  rw [←Finset.sum_filter]
  simp [models,mul_comm]

/-- One public unit clause fixes each distinct control. -/
def pinned (target : Fin n→Bool) : CNF (Fin n) := List.ofFn fun i=>[(i,target i)]

theorem pinned_eval (target a : Fin n→Bool) : (pinned target).eval a=true ↔ a=target := by
  simp only [pinned,CNF.eval,List.all_eq_true,List.mem_ofFn,CNF.Clause.eval,List.any_cons,
    List.any_nil,Bool.or_false,beq_iff_eq]
  constructor
  · intro h; exact funext fun i=>by simpa using h _ ⟨i,rfl⟩
  · rintro rfl _ ⟨i,rfl⟩; simp

theorem pinned_count (target : Fin n→Bool) : (models (pinned target)).card=1 := by
  have singleton : models (pinned target)={target} := by
    ext a; simp [models,pinned_eval]
  simp [singleton]

theorem pinned_average (target : Fin n→Bool) :
    averageGap (pinned target)=peak (pinned target)/(2:ℝ)^n := by
  rw [average_count,pinned_count,peak_calibration _ ⟨target,(pinned_eval _ _).2 rfl⟩]
  simp

end PhysicalPnp.TourSwitchClauseRouter
