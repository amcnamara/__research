import PhysicalPnp.WarmCavityMessagesCost

/-! Normalized true/false probability readout from the exact integer pair
computed by the depth-limited cavity evaluator. -/

namespace PhysicalPnp.WarmCavityMessages

def probability {K : Type*} [Field K] (bit : Bool) (r : K) : K :=
  if bit then r/(1+r) else 1/(1+r)

def reading {K : Type*} [Field K] (bit : Bool) (w : Weights) : K :=
  (if bit then (w.2:K) else w.1) / (w.1+w.2)

theorem reading_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (b : Bool) {w : Weights} (h : Positive w) : (reading b w : K) = probability b (odds w) := by
  have ha : 0 < (w.1:K) := by exact_mod_cast h.1
  have hb : 0 < (w.2:K) := by exact_mod_cast h.2
  cases b <;> dsimp [reading,probability,odds] <;> field_simp

theorem probability_range (b : Bool) {r : ℝ} (hr : 0 < r) :
    0 < probability b r ∧ probability b r ≤ 1 := by
  cases b <;> dsimp [probability] <;> constructor
  all_goals first | positivity | rw [div_le_one (by positivity)]; linarith

private theorem monotone_difference {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    |Real.log (1+r)-Real.log (1+s)| ≤ |Real.log r-Real.log s| := by
  have hs := hr.trans_le hrs
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by positivity) (by linarith))),
    abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hr hrs))]
  have ratio : (1+s)/(1+r) ≤ s/r := by rw [div_le_div_iff₀ (by positivity) hr]; nlinarith
  have bound := Real.log_le_log (by positivity : 0 < (1+s)/(1+r)) ratio
  rw [Real.log_div (by positivity) (by positivity),Real.log_div hs.ne' hr.ne'] at bound
  linarith

private theorem log_one_add_error {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    |Real.log (1+r)-Real.log (1+s)| ≤ |Real.log r-Real.log s| := by
  rcases le_total r s with h|h
  · exact monotone_difference hr h
  · simpa only [abs_sub_comm (Real.log (1+s)),abs_sub_comm (Real.log s)] using monotone_difference hs h

theorem probability_log_error (b : Bool) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    |Real.log (probability b r) - Real.log (probability b s)| ≤ |Real.log r-Real.log s| := by
  have neg (a c : ℝ) : |-a - -c| = |a-c| := by rw [neg_sub_neg,abs_sub_comm]
  have false_eq (t : ℝ) : Real.log (probability false t) = - Real.log (1+t) := by
    simp [probability,one_div,Real.log_inv]
  cases b
  · simpa only [false_eq,neg] using log_one_add_error hr hs
  · have reciprocal (t : ℝ) (ht : 0 < t) : probability true t = probability false t⁻¹ := by
      dsimp [probability]
      field_simp [ht.ne']
      ring
    rw [reciprocal _ hr,reciprocal _ hs,false_eq,false_eq,neg]
    have h := log_one_add_error (inv_pos.mpr hr) (inv_pos.mpr hs)
    simpa only [Real.log_inv,neg] using h

private theorem prob_le_log_ordered {p q : ℝ} (hp : 0 < p) (order : p ≤ q) (hq : q ≤ 1) :
    |p-q| ≤ |Real.log p-Real.log q| := by
  have pos := hp.trans_le order
  have h := Real.log_le_sub_one_of_pos (div_pos hp pos)
  rw [Real.log_div hp.ne' pos.ne'] at h
  have step : q-p ≤ (q-p)/q := (le_div_iff₀ pos).mpr (mul_le_of_le_one_right (sub_nonneg.mpr order) hq)
  have eq : (q-p)/q = 1-p/q := by field_simp
  rw [eq] at step
  rw [abs_of_nonpos (sub_nonpos.mpr order),abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hp order))]
  linarith

theorem probability_error (b : Bool) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    |probability b r - probability b s| ≤ |Real.log r-Real.log s| := by
  apply le_trans _ (probability_log_error b hr hs)
  obtain ⟨pr,upperR⟩ := probability_range b hr
  obtain ⟨ps,upperS⟩ := probability_range b hs
  rcases le_total (probability b r) (probability b s) with h|h
  · exact prob_le_log_ordered pr h upperS
  · simpa only [abs_sub_comm (probability b s),abs_sub_comm (Real.log (probability b s))] using
      prob_le_log_ordered ps h upperR

theorem cast_factor (b : Bool) (r : ℚ) : ((factor b r : ℚ):ℝ) = factor b (r:ℝ) := by
  cases b <;> dsimp [factor] <;> push_cast <;> rfl

theorem cast_aggregate (a : ℚ) (C : List (Bool × A)) (f : A → ℚ) :
    ((aggregate a C f : ℚ):ℝ) = aggregate (a:ℝ) C (fun v => (f v:ℝ)) := by
  unfold aggregate
  push_cast
  simp [List.map_map,Function.comp_def,cast_factor]

theorem cast_odds (w : Weights) : ((odds w : ℚ):ℝ) = odds w := by simp [odds]

theorem cast_probability (b : Bool) (r : ℚ) : ((probability b r : ℚ):ℝ) = probability b (r:ℝ) := by
  cases b <;> simp [probability]

/-- All data, both output weights, the reference probability and the error
tolerance are rational. Logarithms are used only in the proof. -/
theorem rational_error (T : Tree A) (branch : ∀ u, (T.children u).length ≤ 4)
    (hu : ∀ u, Positive (T.unary u)) (target : A → ℚ) (ht : ∀ u, 0 < target u)
    (recursion : ∀ u, target u = aggregate (odds (T.unary u)) (T.children u) target)
    (K : ℕ) (hk : 0 < K) (u : A) (b : Bool) :
    |reading b (eval T (levels K) u) - probability b (target u)| ≤ (1:ℚ)/K := by
  let t (v : A) := (target v:ℝ)
  have positive (v : A) : 0 < t v := by dsimp [t]; exact_mod_cast ht v
  have step (v : A) : t v = aggregate (odds (T.unary v)) (T.children v) t := by
    have eq := congrArg (fun q : ℚ => (q:ℝ)) (recursion v)
    simpa only [t,cast_aggregate,cast_odds] using eq
  have h := (probability_error b (odds_pos (eval_pos T hu (levels K) u)) (positive u)).trans
    (accuracy T branch hu t positive step K hk u)
  rw [reading_eq b (eval_pos T hu (levels K) u)]
  rw [← cast_odds,← cast_probability] at h
  dsimp only [t] at h
  rw [← cast_probability] at h
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact h

theorem rational_zero_error (T : Tree A) (branch : ∀ u, (T.children u).length ≤ 4)
    (hu : ∀ u, Positive (T.unary u)) (target : A → ℚ) (ht : ∀ u, 0 < target u)
    (recursion : ∀ u, target u = aggregate (odds (T.unary u)) (T.children u) target)
    (K : ℕ) (hk : 0 < K) (u : A) :
    let w := eval T (levels K) u
    |(w.1:ℚ)/(w.1+w.2) - 1/(1+target u)| ≤ (1:ℚ)/K :=
  rational_error T branch hu target ht recursion K hk u false

end PhysicalPnp.WarmCavityMessages
