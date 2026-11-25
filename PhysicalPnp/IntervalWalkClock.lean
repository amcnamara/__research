import Mathlib.Tactic

/-! A finite-time fair walk absorbed at the ends of an integer interval.
Survival and elapsed time are expectations under the explicit transition.
The quadratic potential gives both upper and lower first-passage bounds. -/
namespace PhysicalPnp.IntervalWalkClock

def active (d i : ℕ) : ℚ := if 0 < i ∧ i < d then 1 else 0

def step (d : ℕ) (f : ℕ → ℚ) (i : ℕ) : ℚ :=
  if 0 < i ∧ i < d then (f (i-1)+f (i+1))/2 else f i

def after (d : ℕ) : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f => f
  | t+1, f => after d t (step d f)

def survival (d t : ℕ) := after d t (active d)
def elapsed (d t i : ℕ) := ∑ k∈Finset.range t, survival d k i
def potential (d i : ℕ) : ℚ := (i:ℚ)*((d-i:ℕ):ℚ)

theorem next (d t : ℕ) (f : ℕ → ℚ) : after d (t+1) f=step d (after d t f) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih => exact ih (step d f)

theorem positive (d t : ℕ) {f : ℕ → ℚ} (h : ∀ i, 0≤f i) : ∀ i, 0≤after d t f i := by
  induction t generalizing f with
  | zero => exact h
  | succ t ih =>
    apply ih
    intro i
    unfold step
    split
    · exact div_nonneg (add_nonneg (h _) (h _)) (by norm_num)
    · exact h _

theorem mono (d t : ℕ) {f g : ℕ → ℚ} (h : ∀ i, f i≤g i) : ∀ i, after d t f i≤after d t g i := by
  induction t generalizing f g with
  | zero => exact h
  | succ t ih =>
    apply ih
    intro i
    unfold step
    split
    · linarith [h (i-1),h (i+1)]
    · exact h _

theorem affine (d t : ℕ) (a b : ℚ) (f g : ℕ → ℚ) :
    after d t (fun i => a*f i+b*g i) = fun i => a*after d t f i+b*after d t g i := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    have dist : step d (fun i => a*f i+b*g i)=fun i => a*step d f i+b*step d g i := by
      funext i; unfold step; split <;> ring
    exact (congrArg (after d t) dist).trans (ih _ _)

theorem constant (d t : ℕ) (c : ℚ) : after d t (fun _ => c) = fun _ => c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [next,ih]; funext i; unfold step; split <;> ring

theorem survival_bounds (d t i : ℕ) : 0≤survival d t i ∧ survival d t i≤1 := by
  have lo (i) : 0≤active d i := by unfold active; split <;> norm_num
  have hi (i) : active d i≤1 := by unfold active; split <;> norm_num
  exact ⟨positive d t lo i,(mono d t hi i).trans_eq (congrFun (constant d t 1) i)⟩

theorem outside (d t i : ℕ) (h : ¬(0 < i ∧ i < d)) : survival d t i=0 := by
  induction t with
  | zero => simp [survival,after,active,h]
  | succ t ih => rw [survival,next]; simpa [step,h] using ih

private theorem decrease (d i : ℕ) : step d (active d) i ≤ active d i := by
  by_cases h : 0 < i ∧ i < d
  · simp only [step,h,and_self,if_true]
    have upper (k) : active d k ≤ 1 := by unfold active; split <;> norm_num
    rw [show active d i=1 by simp [active,h]]
    linarith [upper (i-1),upper (i+1)]
  · simp [step,h]

theorem survival_anti (d i : ℕ) : Antitone (fun t => survival d t i) :=
  antitone_nat_of_succ_le fun t => mono d t (decrease d) i

theorem drift (d : ℕ) : step d (potential d) = fun i => potential d i-active d i := by
  funext i
  by_cases h : 0 < i ∧ i < d
  · have a : 1 ≤ i := h.1
    have b : i+1≤d := h.2
    have c : i-1≤d := by omega
    simp only [step,active,h,if_true,potential,Nat.cast_sub a,Nat.cast_sub b,Nat.cast_sub c,
      Nat.cast_sub h.2.le,Nat.cast_add,Nat.cast_one,and_self]
    ring
  · simp [step,active,h]

theorem budget (d t i : ℕ) : elapsed d t i + after d t (potential d) i = potential d i := by
  induction t with
  | zero => simp [elapsed,after]
  | succ t ih =>
    have diff := congrFun (affine d t 1 (-1) (potential d) (active d)) i
    simp only [one_mul,neg_one_mul,←sub_eq_add_neg] at diff
    change (∑ k∈Finset.range (t+1), survival d k i) + after d t (step d (potential d)) i = _
    rw [Finset.sum_range_succ,drift,diff]
    change elapsed d t i + survival d t i + (after d t (potential d) i-survival d t i) = _
    linarith

theorem time_bounds (d t i : ℕ) : (t:ℚ)*survival d t i ≤ elapsed d t i ∧ elapsed d t i ≤ t := by
  constructor
  · calc
      _ = ∑ _k∈Finset.range t, survival d t i := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => survival_anti d i (Finset.mem_range.mp hk).le
  · calc
      _ ≤ ∑ _k∈Finset.range t, (1:ℚ) := Finset.sum_le_sum fun k _ => (survival_bounds d k i).2
      _ = _ := by simp

theorem potential_bound (d i : ℕ) : potential d i ≤ (d:ℚ)^2/4 * active d i := by
  by_cases h : 0 < i ∧ i < d
  · simp [potential,active,h,Nat.cast_sub h.2.le]
    nlinarith [sq_nonneg ((d:ℚ)-2*i)]
  · simp only [active,h,if_false,mul_zero,potential]
    rcases eq_or_ne i 0 with rfl|pos
    · simp
    · have hd : d ≤ i := by omega
      simp [Nat.sub_eq_zero_of_le hd]

theorem residual (d t i : ℕ) :
    0 ≤ after d t (potential d) i ∧ after d t (potential d) i ≤ (d:ℚ)^2/4 * survival d t i := by
  have scaled := congrFun (affine d t ((d:ℚ)^2/4) 0 (active d) (active d)) i
  simp only [zero_mul,add_zero] at scaled
  exact ⟨positive d t (fun k => by unfold potential; positivity) i,
    (mono d t (potential_bound d) i).trans_eq scaled⟩

/-- Upper tail for the time to either boundary, at any starting site. -/
theorem survival_time (d t i : ℕ) : (t:ℚ)*survival d t i ≤ potential d i := by
  linarith [(time_bounds d t i).1,(residual d t i).1,budget d t i]

/-- The expected truncated time approaches the quadratic first-passage
time with an explicit finite error bound, including the two endpoints. -/
theorem truncation_error (d t i : ℕ) :
    0 ≤ potential d i-elapsed d t i ∧
    (4*(t:ℚ))*(potential d i-elapsed d t i) ≤ (d:ℚ)^2*potential d i := by
  have identity := budget d t i
  have rem := residual d t i
  have distance : 0 ≤ (d:ℚ)^2 := sq_nonneg _
  have error := mul_le_mul_of_nonneg_left rem.2 (show (0:ℚ) ≤ 4*t by positivity)
  have tail := mul_le_mul_of_nonneg_left (survival_time d t i) distance
  constructor
  · linarith only [identity,rem.1]
  · rw [show potential d i-elapsed d t i=after d t (potential d) i by linarith only [identity]]
    nlinarith only [error,tail]

/-- Starting at the center, a constant probability of reaching a boundary
needs quadratically many fair local ticks. -/
theorem center_clock (r t : ℕ) : (r:ℚ)^2*(1-survival (2*r) t r) ≤ t := by
  have center : potential (2*r) r=(r:ℚ)^2 := by simp [potential,two_mul,pow_two]
  have h := budget (2*r) t r
  rw [center] at h
  have rem := (residual (2*r) t r).2
  push_cast at rem
  nlinarith only [h,rem,(time_bounds (2*r) t r).2]

end PhysicalPnp.IntervalWalkClock
