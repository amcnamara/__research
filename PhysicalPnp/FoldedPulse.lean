import PhysicalPnp.FoldedSATEvaluator

/-! A compact continuous trace with a triangular pulse on exactly the
accepted assignment intervals. The orbit of any point that enters the
middle of the fold loses its remaining height at a boundary value. -/
namespace PhysicalPnp.FoldedSAT.Pulse

open RobustWitness (Formula)
open RobustRibbon (Interval)

section Gates
variable {K : Type*} [Field K] [LinearOrder K]

def height (t : K) : K := max 0 (min (2*t) (2*(1-t)))
def value (F : Formula n) (x : K) : K :=
  max 0 (min (height (fold^[n] x)) (RobustWitness.score F (values n x)))

end Gates

noncomputable section

theorem height_bounds (t : ℝ) : 0 ≤ height t ∧ height t ≤ 1 := by
  refine ⟨le_max_left .., max_le zero_le_one ?_⟩
  rcases le_total t (1/2) with h | h
  · exact (min_le_left ..).trans (by linarith)
  · exact (min_le_right ..).trans (by linarith)

theorem bounds (F : Formula n) (x : ℝ) : 0 ≤ value F x ∧ value F x ≤ 1 :=
  ⟨le_max_left .., max_le zero_le_one ((min_le_left ..).trans (height_bounds _).2)⟩

theorem continuous_value (F : Formula n) : Continuous (value (K := ℝ) F) := by
  have orbit := continuous_fold.iterate n
  have ht : Continuous (fun x : ℝ => height (fold^[n] x)) :=
    continuous_const.max ((continuous_const.mul orbit).min
      (continuous_const.mul (continuous_const.sub orbit)))
  have v : Continuous (values (K := ℝ) n) :=
    continuous_pi fun i => continuous_select.comp (continuous_fold.iterate i.val)
  have vertical := (RobustWitness.continuous F).comp
    (v.prodMk (continuous_const (y := (0 : ℝ))))
  have score : (fun x : ℝ => RobustWitness.score F (values n x)) =
      (fun x => (3 - RobustWitness.field F (values n x, (0:ℝ)))/4) := by
    funext x
    unfold RobustWitness.field
    ring
  exact continuous_const.max (ht.min (score ▸ (continuous_const.sub vertical).div_const 4))

theorem on_pack (F : Formula n) (s : Fin n → Bool) (t : Interval) :
    value F (pack n s t).val = if F.eval s then height t.val else 0 := by
  obtain ⟨digits,tip⟩ := itinerary s t
  rw [value,digits,tip,RobustWitness.score_corner]
  obtain ⟨lo,hi⟩ := height_bounds t.val
  cases F.eval s <;> simp [min_eq_left hi,min_eq_right lo,max_eq_right lo]

theorem from_branch_or_middle (x : Interval) :
    (∃ b t, branch b t = x) ∨ x.val ∈ Set.Icc (1/4 : ℝ) (3/4) := by
  obtain ⟨lo,hi⟩ := x.2
  by_cases left : x.val ≤ 1/4
  · left
    refine ⟨false, ⟨4*x.val, by constructor <;> linarith⟩, Subtype.ext ?_⟩
    change 4*x.val/4 = x.val
    ring
  by_cases right : 3/4 ≤ x.val
  · left
    refine ⟨true, ⟨4*(1-x.val), by constructor <;> linarith⟩, Subtype.ext ?_⟩
    change 1-4*(1-x.val)/4 = x.val
    ring
  exact Or.inr ⟨(lt_of_not_ge left).le, (lt_of_not_ge right).le⟩

theorem middle_fold {x : ℝ} (inside : x ∈ Set.Icc (1/4 : ℝ) (3/4)) : fold x = 1 := by
  obtain ⟨lo,hi⟩ := inside
  exact min_eq_left (le_min (by linarith) (by linarith))

private theorem fold_endpoint {x : ℝ} (edge : x = 0 ∨ x = 1) : fold x = 0 := by
  rcases edge with rfl | rfl <;> norm_num [fold]

theorem iterate_endpoint (n : ℕ) {x : ℝ} (edge : x = 0 ∨ x = 1) :
    fold^[n] x = 0 ∨ fold^[n] x = 1 := by
  induction n with
  | zero => exact edge
  | succ n ih => exact Or.inl ((Function.iterate_succ_apply' ..).trans (fold_endpoint ih))

/-- Between the encoded intervals the shared orbit has already hit a
boundary, even if a clause sees fractional input coordinates there. -/
theorem packed_or_endpoint (n : ℕ) (x : Interval) :
    (∃ s t, pack n s t = x) ∨ fold^[n] x.val = 0 ∨ fold^[n] x.val = 1 := by
  induction n generalizing x with
  | zero => exact Or.inl ⟨Fin.elim0, x, rfl⟩
  | succ n ih =>
    rcases from_branch_or_middle x with ⟨b,u,rfl⟩ | middle
    · rcases ih u with ⟨s,t,rfl⟩ | edge
      · exact Or.inl ⟨Fin.cons b s, t, by simp [pack,Function.comp_def]⟩
      · right
        rwa [Function.iterate_succ_apply,(inverse b u).1]
    · right
      rw [Function.iterate_succ_apply,middle_fold middle]
      exact iterate_endpoint n (Or.inr rfl)

theorem at_endpoint (F : Formula n) {x : ℝ} (edge : fold^[n] x = 0 ∨ fold^[n] x = 1) :
    value F x = 0 := by
  have h : height (fold^[n] x) = 0 := by
    rcases edge with h | h <;> rw [h] <;> norm_num [height]
  exact max_eq_left (h ▸ min_le_left _ _)

theorem positive_iff (F : Formula n) (x : Interval) :
    0 < value F x.val ↔ ∃ s t, pack n s t = x ∧ F.eval s = true ∧ 0 < height t.val := by
  constructor
  · intro h
    rcases packed_or_endpoint n x with ⟨s,t,rfl⟩ | edge
    · rw [on_pack] at h
      cases hs : F.eval s with
      | false => simp [hs] at h
      | true => exact ⟨s,t,rfl,hs,by simpa [hs] using h⟩
    · rw [at_endpoint F edge] at h
      exact (lt_irrefl _ h).elim
  · rintro ⟨s,t,rfl,ok,h⟩
    simpa [on_pack,ok] using h

theorem peak_iff (F : Formula n) : (∃ x : Interval, value F x.val = 1) ↔ ∃ s, F.eval s = true := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨s,_,_,ok,_⟩ := (positive_iff F x).mp (h ▸ zero_lt_one)
    exact ⟨s,ok⟩
  · rintro ⟨s,ok⟩
    refine ⟨pack n s ⟨1/2, by constructor <;> norm_num⟩,?_⟩
    rw [on_pack,ok]
    norm_num [height]

end
end PhysicalPnp.FoldedSAT.Pulse
