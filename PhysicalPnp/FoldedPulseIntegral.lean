import PhysicalPnp.FoldedPulse
import PhysicalPnp.QuarterPulseIntegral

/-! The executable clause circuit and the recursively expanded pulse
coincide on the full interval. This identifies what an ordinary integral
of the compact circuit measures on each original input file. -/
namespace PhysicalPnp.FoldedSAT.Pulse

open RobustWitness (Formula)
open RobustRibbon (Interval)
open MeasureTheory

noncomputable section

private theorem tree_branch (live : QuarterPulse.Assignment (n+1) → Bool)
    (b : Bool) (t : Interval) :
    QuarterPulse.pulse (n+1) live (branch b t).val =
      QuarterPulse.pulse n (QuarterPulse.child live b) t.val := by
  obtain ⟨lo,hi⟩ := t.2
  cases b
  · change QuarterPulse.pulse (n+1) live (t.val/4) = _
    rw [QuarterPulse.left n live (by linarith)]
    ring_nf
  · change QuarterPulse.pulse (n+1) live (1-t.val/4) = _
    rw [QuarterPulse.right n live (by linarith)]
    ring_nf

private theorem tree_pack (live : QuarterPulse.Assignment n → Bool)
    (s : Fin n → Bool) (t : Interval) :
    QuarterPulse.pulse n live (pack n s t).val = if live s then height t.val else 0 := by
  induction n with
  | zero =>
    have eq : (Fin.elim0 : Fin 0 → Bool) = s := Subsingleton.elim _ _
    simp [pack,QuarterPulse.zero_eq,eq,QuarterPulse.tent,height]
  | succ n ih =>
    rw [pack,tree_branch,ih]
    have glue : Fin.cons (s 0) (s ∘ Fin.succ) = s := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp [QuarterPulse.child,glue]

private theorem tree_endpoint (live : QuarterPulse.Assignment n → Bool) (x : Interval)
    (edge : fold^[n] x.val = 0 ∨ fold^[n] x.val = 1) : QuarterPulse.pulse n live x.val = 0 := by
  induction n generalizing x with
  | zero =>
    change x.val = 0 ∨ x.val = 1 at edge
    exact QuarterPulse.outside _ _ _ (edge.imp le_of_eq (fun h => h.ge))
  | succ n ih =>
    rcases from_branch_or_middle x with ⟨b,t,rfl⟩ | middle
    · rw [tree_branch]
      apply ih
      rwa [Function.iterate_succ_apply,(inverse b t).1] at edge
    · exact QuarterPulse.gap n live middle.1 middle.2

theorem eq_tree (F : Formula n) (x : Interval) :
    value F x.val = QuarterPulse.pulse n (fun s => F.eval s) x.val := by
  rcases packed_or_endpoint n x with ⟨s,t,rfl⟩ | edge
  · rw [on_pack,tree_pack]
  · rw [at_endpoint F edge, tree_endpoint _ _ edge]

abbrev models (F : Formula n) := Fintype.card {s : Fin n → Bool // F.eval s = true}

theorem models_pos (F : Formula n) : 0 < models F ↔ ∃ s, F.eval s = true := by
  rw [models,Fintype.card_pos_iff]
  exact ⟨fun ⟨s⟩ => ⟨s.val,s.property⟩, fun ⟨s,h⟩ => ⟨⟨s,h⟩⟩⟩

theorem response (F : Formula n) (φ : ℝ → ℝ) (cont : Continuous φ) (zero : φ 0 = 0) :
    (∫ x in (0:ℝ)..1, φ (value F x)) =
      (models F : ℝ) * (∫ y in (0:ℝ)..1, φ y) / 4^n := by
  have eq := QuarterPulse.integral_response n (fun s => F.eval s) φ cont zero
  rw [QuarterPulse.liveCount_eq_card] at eq
  refine (intervalIntegral.integral_congr ?_).trans eq
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact congrArg φ (eq_tree F ⟨x,hx⟩)

theorem moment (F : Formula n) (p : ℕ) (hp : 0 < p) :
    (∫ x in (0:ℝ)..1, (value F x)^p) = (models F : ℝ) / (((p:ℝ)+1)*4^n) := by
  have eq := QuarterPulse.integral_moment n (fun s => F.eval s) p hp
  rw [QuarterPulse.liveCount_eq_card] at eq
  refine (intervalIntegral.integral_congr ?_).trans eq
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact congrArg (·^p) (eq_tree F ⟨x,hx⟩)

def area (F : Formula n) : ℝ := ∫ x in (0:ℝ)..1, value F x

theorem area_eq (F : Formula n) : area F = (models F : ℝ)/(2*4^n) := by
  convert moment F 1 (by decide) using 1 <;> norm_num [area]

theorem area_pos (F : Formula n) : 0 < area F ↔ ∃ s, F.eval s = true := by
  rw [area_eq,div_pos_iff_of_pos_right (by positivity),Nat.cast_pos,models_pos]

theorem raw_positive (w : Word) :
    0 < area (RobustWitness.load w).source ↔ HistoryCNF.BinarySAT w :=
  (area_pos _).trans (RobustWitness.load_sat w)

end
end PhysicalPnp.FoldedSAT.Pulse
