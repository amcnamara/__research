import PhysicalPnp.QuantumSearchDecisionRegister

/-! Robustness to different setup states on each matched yes/no pair.
If preparation already distinguishes the two raw descriptions, account
for that signal in the distance budget. Independent choices of global
phase for the unmarked preparations leave their measurements invariant. -/

namespace PhysicalPnp.QuantumSearchDecision

open QuantumSearchHybrid (State Reader run distance rss pack)
open QuantumSearchRegister (Device Memory reader)
open private rss_sq rss_le rss_add from PhysicalPnp.QuantumSearchHybrid
open private gap from PhysicalPnp.QuantumSearchDecision
open private free free_run from PhysicalPnp.QuantumSearchDecisionRegister

noncomputable section
variable {A X K H : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup H] [NormedSpace ℂ H]

omit [DecidableEq A] in
private theorem reference_dist (d : Device A X K) (u v : Memory A) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (t : ℕ) : ‖run (reader d u hu) none t-run (reader d v hv) none t‖=‖u-v‖ := by
  induction t with
  | zero => exact (congrArg norm (d.load.map_sub u v).symm).trans (d.load.norm_map _)
  | succ t ih =>
    change ‖d.steps t _-d.steps t _‖=_
    rw [←map_sub,LinearIsometry.norm_map,ih]

private theorem sqrt_rss {I : Type*} [Fintype I] (f : I→ℝ) : Real.sqrt (∑i,f i^2)=rss f := by
  rw [←rss_sq]
  exact Real.sqrt_sq (show 0≤rss f from norm_nonneg (pack f))

theorem leakage (d : Device A X K) (y z : X→Memory A) (hy : ∀i,‖y i‖=1) (hz : ∀i,‖z i‖=1)
    (m : Measurement (State X K) H) (t : ℕ)
    (yes : ∀i,4/5≤probability m (run (reader d (y i) (hy i)) (some i) t))
    (no : ∀i,probability m (run (reader d (z i) (hz i)) none t)≤1/5) :
    Real.sqrt ((Fintype.card X:ℝ)/5)≤
      2*t*Real.sqrt (Fintype.card A:ℝ)+Real.sqrt (∑i,‖y i-z i‖^2) := by
  let change := fun i=>distance (reader d (y i) (hy i)) t i
  let drift := fun i=>‖y i-z i‖
  let q : ℝ := Real.sqrt (1/5)
  have each (i : X) : q≤change i+drift i := by
    let orig := run (reader d (y i) (hy i)) (some i) t
    let ref := run (reader d (y i) (hy i)) none t
    let alt := run (reader d (z i) (hz i)) none t
    have g : q≤‖orig-alt‖ := by
      simpa only [Real.sqrt_sq (norm_nonneg (orig-alt))] using
        Real.sqrt_le_sqrt (gap m orig alt (yes i) (no i))
    have near := dist_triangle orig ref alt
    simp only [dist_eq_norm] at near
    exact (g.trans near).trans_eq (congrArg (‖orig-ref‖+·) (reference_dist d _ _ (hy i) (hz i) t))
  have cst : Real.sqrt ((Fintype.card X:ℝ)/5)=rss (fun _ : X=>q) := by
    rw [←sqrt_rss]; simp [q,div_eq_mul_inv]
  have limit : rss change≤2*t*Real.sqrt (Fintype.card A:ℝ) := by
    have h : (rss change)^2≤4*(Fintype.card A:ℝ)*(t:ℝ)^2 := by
      rw [rss_sq]; exact reference_budget d y hy t
    have square : (2*(t:ℝ)*Real.sqrt (Fintype.card A:ℝ))^2=4*(Fintype.card A:ℝ)*(t:ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    nlinarith only [h,square,show 0≤2*(t:ℝ)*Real.sqrt (Fintype.card A:ℝ) by positivity]
  calc
    _ = rss (fun _ : X=>q) := cst
    _ ≤ rss (fun i=>change i+drift i) := rss_le (fun _=>Real.sqrt_nonneg _) each
    _ ≤ rss change+rss drift := rss_add change drift
    _ ≤ _ := by rw [sqrt_rss]; exact add_le_add_right limit _

omit [DecidableEq A] in
private theorem phase_free (d : Device A X K) (z : Memory A) (hz : ‖z‖=1) (c : ℂ) (hc : ‖c‖=1)
    (m : Measurement (State X K) H) (t : ℕ) :
    probability m (run (reader d (c • z) (by rw [norm_smul,hc,hz,mul_one])) none t) =
    probability m (run (reader d z hz) none t) := by
  rw [←free_run,←free_run]
  change ‖m.accept (free d.steps t (d.load (c • z)))‖^2=‖m.accept (free d.steps t (d.load z))‖^2
  simp only [map_smul,norm_smul,hc,one_mul]

/-- The leakage term may use any separate unit scalar on each no state,
so a physically unobservable difference of global phase has zero price. -/
theorem phase_invariant (d : Device A X K) (y z : X→Memory A) (hy : ∀i,‖y i‖=1) (hz : ∀i,‖z i‖=1)
    (c : X→ℂ) (hc : ∀i,‖c i‖=1) (m : Measurement (State X K) H) (t : ℕ)
    (yes : ∀i,4/5≤probability m (run (reader d (y i) (hy i)) (some i) t))
    (no : ∀i,probability m (run (reader d (z i) (hz i)) none t)≤1/5) :
    Real.sqrt ((Fintype.card X:ℝ)/5)≤
      2*t*Real.sqrt (Fintype.card A:ℝ)+Real.sqrt (∑i,‖y i-c i • z i‖^2) := by
  apply leakage d y (fun i=>c i • z i) hy (fun i=>by rw [norm_smul,hc,hz,mul_one]) m t yes
  intro i
  rw [phase_free d _ (hz i) _ (hc i) m t]
  exact no i

end
end PhysicalPnp.QuantumSearchDecision
