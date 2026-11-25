import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

/-! Put a unit-height tent at each accepted leaf of the quarter fold.
The first bit selects the left or right quarter. Each live leaf then
contributes the same amount to every continuous response vanishing at zero. -/

namespace PhysicalPnp.QuarterPulse

open MeasureTheory

abbrev Assignment (n : ℕ) := Fin n → Bool

def child (live : Assignment (n+1) → Bool) (b : Bool) (tail : Assignment n) : Bool :=
  live (Fin.cons b tail)

def liveCount (n : ℕ) (live : Assignment n → Bool) : ℕ :=
  (Finset.univ.filter fun s => live s = true).card

theorem liveCount_eq_card (n : ℕ) (live : Assignment n → Bool) :
    liveCount n live = Fintype.card {s : Assignment n // live s = true} :=
  (Fintype.card_subtype _).symm

theorem liveCount_zero (live : Assignment 0 → Bool) :
    liveCount 0 live = if live Fin.elim0 then 1 else 0 := by
  rw [liveCount,Finset.card_filter,Finset.univ_unique,Finset.sum_singleton]
  exact congrArg (fun s : Assignment 0 => if live s then 1 else 0) (Subsingleton.elim _ _)

theorem liveCount_succ (n : ℕ) (live : Assignment (n+1) → Bool) :
    liveCount (n+1) live = liveCount n (child live false) + liveCount n (child live true) := by
  simp only [liveCount,Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
    (fun s => if live s then 1 else 0),Fintype.sum_prod_type,Fintype.sum_bool]
  exact add_comm _ _

noncomputable section

def tent (x : ℝ) : ℝ := max 0 (min (2*x) (2*(1-x)))

def pulse : (n : ℕ) → (Assignment n → Bool) → ℝ → ℝ
  | 0, live, x => if live Fin.elim0 then tent x else 0
  | n+1, live, x =>
    pulse n (child live false) (4*x) + pulse n (child live true) (4*(1-x))

theorem zero_eq (live : Assignment 0 → Bool) (x : ℝ) :
    pulse 0 live x = if live Fin.elim0 then tent x else 0 := rfl

theorem tent_left {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1/2) : tent x = 2*x := by
  rw [tent,min_eq_left (by linarith),max_eq_right (by linarith)]

theorem tent_right {x : ℝ} (lo : 1/2 ≤ x) (hi : x ≤ 1) : tent x = 2*(1-x) := by
  rw [tent,min_eq_right (by linarith),max_eq_right (by linarith)]

theorem tent_peak : tent (1/2) = 1 := by norm_num [tent]

theorem outside (n : ℕ) (live : Assignment n → Bool) (x : ℝ) (off : x ≤ 0 ∨ 1 ≤ x) :
    pulse n live x = 0 := by
  induction n generalizing x with
  | zero =>
    have h : tent x=0 := by
      apply max_eq_left
      rcases off with h | h
      · exact (min_le_left ..).trans (by linarith)
      · exact (min_le_right ..).trans (by linarith)
    simp [pulse,h]
  | succ n ih =>
    rw [pulse,ih,ih,zero_add]
    · rcases off with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rcases off with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

theorem left (n : ℕ) (live : Assignment (n+1) → Bool) {x : ℝ} (h : x ≤ 1/4) :
    pulse (n+1) live x = pulse n (child live false) (4*x) := by
  rw [pulse,outside n (child live true) _ (Or.inr (by linarith)),add_zero]

theorem right (n : ℕ) (live : Assignment (n+1) → Bool) {x : ℝ} (h : 3/4 ≤ x) :
    pulse (n+1) live x = pulse n (child live true) (4*(1-x)) := by
  rw [pulse,outside n (child live false) _ (Or.inr (by linarith)),zero_add]

theorem gap (n : ℕ) (live : Assignment (n+1) → Bool) {x : ℝ} (lo : 1/4 ≤ x) (hi : x ≤ 3/4) :
    pulse (n+1) live x = 0 := by
  rw [pulse,outside n (child live false) _ (Or.inr (by linarith)),
    outside n (child live true) _ (Or.inr (by linarith)),add_zero]

theorem bounds (n : ℕ) (live : Assignment n → Bool) (x : ℝ) :
    0 ≤ pulse n live x ∧ pulse n live x ≤ 1 := by
  induction n generalizing x with
  | zero =>
    rw [zero_eq]
    split
    · refine ⟨le_max_left ..,max_le zero_le_one ?_⟩
      rcases le_or_gt x (1/2) with hx | hx
      · exact (min_le_left ..).trans (by linarith)
      · exact (min_le_right ..).trans (by linarith)
    · exact ⟨le_rfl,zero_le_one⟩
  | succ n ih =>
    by_cases lo : x ≤ 1/4
    · rw [left n live lo]; exact ih _ _
    by_cases hi : 3/4 ≤ x
    · rw [right n live hi]; exact ih _ _
    rw [gap n live (le_of_not_ge lo) (le_of_not_ge hi)]
    exact ⟨le_rfl,zero_le_one⟩

theorem continuous_tent : Continuous tent := continuous_const.max
  ((continuous_const.mul continuous_id).min (continuous_const.mul (continuous_const.sub continuous_id)))

theorem continuous_pulse (n : ℕ) (live : Assignment n → Bool) : Continuous (pulse n live) := by
  induction n with
  | zero =>
    cases h : live Fin.elim0
    · simpa only [pulse,h,Bool.false_eq_true,if_false] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    · simpa only [pulse,h,if_true] using continuous_tent
  | succ n ih =>
    exact ((ih (child live false)).comp (continuous_const.mul continuous_id)).add
      ((ih (child live true)).comp (continuous_const.mul (continuous_const.sub continuous_id)))

theorem compact_support (n : ℕ) (live : Assignment n → Bool) : HasCompactSupport (pulse n live) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0:ℝ)) (b := 1))
  intro x hx
  exact ⟨le_of_not_gt (fun h => hx (outside n live x (.inl h.le))),
    le_of_not_gt (fun h => hx (outside n live x (.inr h.le)))⟩

theorem integrable (n : ℕ) (live : Assignment n → Bool) : Integrable (pulse n live) :=
  (continuous_pulse n live).integrable_of_hasCompactSupport (compact_support n live)

private theorem tent_response (φ : ℝ → ℝ) (cont : Continuous φ) :
    (∫ x in (0:ℝ)..1, φ (tent x)) = ∫ x in (0:ℝ)..1, φ x := by
  have half : (∫ x in (0:ℝ)..1/2, φ (2*x)) = (∫ y in (0:ℝ)..1, φ y)/2 := by
    rw [intervalIntegral.integral_comp_mul_left φ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num [smul_eq_mul,div_eq_inv_mul]
  have first : (∫ x in (0:ℝ)..1/2, φ (tent x)) = (∫ y in (0:ℝ)..1, φ y)/2 := by
    convert_to (∫ x in (0:ℝ)..1/2, φ (2*x)) = _ using 1
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact congrArg φ (tent_left hx.1 hx.2)
    exact half
  have last : (∫ x in (1/2:ℝ)..1, φ (tent x)) = (∫ y in (0:ℝ)..1, φ y)/2 := by
    calc
      _ = ∫ x in (1/2:ℝ)..1, φ (2*(1-x)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact congrArg φ (tent_right hx.1 hx.2)
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => φ (2*t)) 1]
        simpa only [sub_self,show (1:ℝ)-1/2=1/2 by norm_num] using half
  have integrals := (cont.comp continuous_tent).intervalIntegrable (μ := volume)
  calc
    _ = _ + _ := (intervalIntegral.integral_add_adjacent_intervals (integrals 0 (1/2)) (integrals _ 1)).symm
    _ = _ := by simp only [Function.comp_apply,first,last]; ring

private theorem quarter_integral (g : ℝ → ℝ) (cont : Continuous g) (off : ∀ x,1 ≤ x → g x=0) :
    (∫ x in (0:ℝ)..1, g (4*x)) = (∫ y in (0:ℝ)..1, g y)/4 := by
  have tail : (∫ x in (1:ℝ)..4, g x) = 0 := by
    calc
      _ = ∫ _ in (1:ℝ)..4, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact off x hx.1
      _ = 0 := intervalIntegral.integral_zero
  have full := intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable (μ := volume) 0 1) (cont.intervalIntegrable 1 4)
  rw [tail,add_zero] at full
  rw [intervalIntegral.integral_comp_mul_left g (by norm_num : (4:ℝ)≠0)]
  norm_num [smul_eq_mul,←full,div_eq_inv_mul]

/-- Any continuous response with zero reading at zero sees the same uniform
distribution of heights on every live leaf, each of width (4^{-n}). -/
theorem integral_response (n : ℕ) (live : Assignment n → Bool) (φ : ℝ → ℝ)
    (cont : Continuous φ) (zero : φ 0=0) :
    (∫ x in (0:ℝ)..1, φ (pulse n live x)) =
      (liveCount n live : ℝ) * (∫ y in (0:ℝ)..1, φ y) / 4^n := by
  induction n with
  | zero =>
    rw [liveCount_zero]
    cases h : live Fin.elim0
    · simp [pulse,h,zero]
    · simpa [pulse,h] using tent_response φ cont
  | succ n ih =>
    let L (t : ℝ) := φ (pulse n (child live false) t)
    let R (t : ℝ) := φ (pulse n (child live true) t)
    have lc : Continuous L := cont.comp (continuous_pulse ..)
    have rc : Continuous R := cont.comp (continuous_pulse ..)
    have scaledL := quarter_integral L lc (fun x h => by simp [L,outside _ _ x (.inr h),zero])
    have scaledR : (∫ x in (0:ℝ)..1, R (4*(1-x))) = (∫ y in (0:ℝ)..1, R y)/4 := by
      rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => R (4*t)) 1]
      simpa only [sub_self,sub_zero] using
        quarter_integral R rc (fun x h => by simp [R,outside _ _ x (.inr h),zero])
    have disjoint (x : ℝ) : φ (pulse (n+1) live x) = L (4*x) + R (4*(1-x)) := by
      by_cases h : x ≤ 1/4
      · have off := outside n (child live true) (4*(1-x)) (.inr (by linarith))
        simp only [left n live h,R,off,zero,add_zero,L]
      · have off := outside n (child live false) (4*x) (.inr (by linarith))
        simp only [pulse,L,R,off,zero,zero_add]
    have intL : IntervalIntegrable (fun x => L (4*x)) volume 0 1 :=
      (lc.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have intR : IntervalIntegrable (fun x => R (4*(1-x))) volume 0 1 :=
      (rc.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
    simp_rw [disjoint]
    rw [intervalIntegral.integral_add intL intR,scaledL,scaledR,liveCount_succ,Nat.cast_add,pow_succ]
    dsimp only [L,R]
    rw [ih,ih]
    ring

theorem integral_eq (n : ℕ) (live : Assignment n → Bool) :
    (∫ x in (0:ℝ)..1, pulse n live x) = (liveCount n live : ℝ)/(2*4^n) := by
  have eq := integral_response n live id continuous_id rfl
  simp only [id_eq,_root_.integral_id] at eq
  rw [eq]
  ring

/-- Every positive integer moment of the ordinary pulse. -/
theorem integral_moment (n : ℕ) (live : Assignment n → Bool) (p : ℕ) (positive : 0 < p) :
    (∫ x in (0:ℝ)..1, (pulse n live x)^p) = (liveCount n live : ℝ)/(((p:ℝ)+1)*4^n) := by
  rw [integral_response n live (fun y : ℝ => y^p) (continuous_id.pow p) (zero_pow positive.ne'),
    _root_.integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,div_eq_mul_inv,mul_inv_rev]
  ring

end
end PhysicalPnp.QuarterPulse
