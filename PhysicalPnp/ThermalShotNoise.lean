import PhysicalPnp.HotChain
import PhysicalPnp.QuantumReadout

/-! Distinguishing two interior flag probabilities. The single-copy overlap
controls both randomized processing of classical flags and collective
projective measurements of clean square-root states. -/

namespace PhysicalPnp.ThermalShotNoise

open Precision QuantumReadout
open scoped InnerProductSpace
noncomputable section

def affinity (p r : ℝ) := Real.sqrt p * Real.sqrt r + Real.sqrt (1-p) * Real.sqrt (1-r)
def cross (p r : ℝ) := Real.sqrt p * Real.sqrt (1-r) + Real.sqrt (1-p) * Real.sqrt r

private def wedge (p r : ℝ) := Real.sqrt p * Real.sqrt (1-r) - Real.sqrt (1-p) * Real.sqrt r

private theorem unit_identity {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    affinity p r ^ 2 + wedge p r ^ 2 = 1 := by
  calc
    _ = (Real.sqrt p^2 + Real.sqrt (1-p)^2) * (Real.sqrt r^2 + Real.sqrt (1-r)^2) := by
      unfold affinity wedge
      ring
    _ = _ := by rw [Real.sq_sqrt hp.1, Real.sq_sqrt hr.1, Real.sq_sqrt (sub_nonneg.mpr hp.2),
      Real.sq_sqrt (sub_nonneg.mpr hr.2)]; ring

private theorem flag_identity {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    wedge p r * cross p r = p-r := by
  calc
    _ = Real.sqrt p^2 * Real.sqrt (1-r)^2 - Real.sqrt (1-p)^2 * Real.sqrt r^2 := by
      unfold cross wedge
      ring
    _ = _ := by rw [Real.sq_sqrt hp.1, Real.sq_sqrt hr.1, Real.sq_sqrt (sub_nonneg.mpr hp.2),
      Real.sq_sqrt (sub_nonneg.mpr hr.2)]; ring

theorem affinity_loss {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (1-affinity p r ^ 2) * cross p r ^ 2 = (p-r)^2 := by
  have h := unit_identity hp hr
  rw [show 1-affinity p r ^ 2 = wedge p r ^ 2 by linarith, ← mul_pow, flag_identity hp hr]

private theorem binary_bias {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    affinity p r ^ 2 + (p-r)^2 ≤ 1 := by
  have hcr : cross p r≤1 := by
    unfold cross
    nlinarith only [sq_nonneg (Real.sqrt p - Real.sqrt (1-r)), sq_nonneg (Real.sqrt (1-p) - Real.sqrt r),
      Real.sq_sqrt hp.1, Real.sq_sqrt hr.1, Real.sq_sqrt (sub_nonneg.mpr hp.2), Real.sq_sqrt (sub_nonneg.mpr hr.2)]
  have hcr2 : cross p r ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by unfold cross; positivity) hcr 2
  rw [← flag_identity hp hr, mul_pow]
  exact (add_le_add_left (mul_le_of_le_one_right (sq_nonneg _) hcr2) _).trans_eq (unit_identity hp hr)

theorem variance_le_cross {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    p*(1-r) ≤ cross p r ^ 2 := by
  calc
    _ = (Real.sqrt p * Real.sqrt (1-r))^2 := by rw [mul_pow,Real.sq_sqrt hp.1,Real.sq_sqrt (sub_nonneg.mpr hr.2)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2

private theorem from_overlap {t : ℕ} {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (weak : (affinity p r ^ 2)^t ≤ 8/9) : cross p r ^ 2 ≤ 9*t*(p-r)^2 := by
  have h := one_add_mul_sub_le_pow (a := affinity p r ^ 2) (by nlinarith only [sq_nonneg (affinity p r)]) t
  have need : (1:ℝ)/9 ≤ t * (1-affinity p r ^ 2) := by linarith only [weak,h]
  have weighted := mul_le_mul_of_nonneg_right need (sq_nonneg (cross p r))
  rw [mul_assoc, affinity_loss hp hr] at weighted
  linarith only [weighted]

private theorem root_sum {u v a b : ℝ} (hu : 0≤u) (hv : 0≤v) (ha : 0≤a) (hb : 0≤b) :
    Real.sqrt u * Real.sqrt a + Real.sqrt v * Real.sqrt b ≤ Real.sqrt (u+v) * Real.sqrt (a+b) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (add_nonneg hu hv), Real.sq_sqrt (add_nonneg ha hb)]
  calc
    _ ≤ (Real.sqrt u^2+Real.sqrt v^2)*(Real.sqrt a^2+Real.sqrt b^2) := by
      nlinarith only [sq_nonneg (Real.sqrt u * Real.sqrt b - Real.sqrt v * Real.sqrt a)]
    _ = _ := by rw [Real.sq_sqrt hu,Real.sq_sqrt hv,Real.sq_sqrt ha,Real.sq_sqrt hb]

private theorem merge {u v a b x y s t : ℝ} (hu : 0≤u) (hv : 0≤v) (ha : 0≤a) (hb : 0≤b)
    (hx : 0≤x) (hy : 0≤y) (hs : 0≤s) (ht : 0≤t) :
    (Real.sqrt u*Real.sqrt a)*(Real.sqrt x*Real.sqrt s) +
      (Real.sqrt v*Real.sqrt b)*(Real.sqrt y*Real.sqrt t) ≤
    Real.sqrt (u*x+v*y)*Real.sqrt (a*s+b*t) := by
  have bound := root_sum (mul_nonneg hu hx) (mul_nonneg hv hy) (mul_nonneg ha hs) (mul_nonneg hb ht)
  rw [Real.sqrt_mul hu,Real.sqrt_mul hv,Real.sqrt_mul ha,Real.sqrt_mul hb] at bound
  linarith only [bound]

private theorem accept_mem {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {t : ℕ} (test : ShotTest t) :
    test.accept p ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨?_, test.accept_le_one hp⟩
  induction test with
  | leaf a => exact a.property.1
  | shot miss hit hm hh => exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) hm) (mul_nonneg hp.1 hh)

/-- Discarding the flag transcript in favor of any randomized binary decision
can only increase its Bhattacharyya coefficient. -/
theorem transcript_affinity {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    {t : ℕ} (test : ShotTest t) : (affinity p r)^t ≤ affinity (test.accept p) (test.accept r) := by
  induction test with
  | leaf a =>
    simp only [pow_zero, ShotTest.accept, affinity, ← sq,Real.sq_sqrt a.property.1,
      Real.sq_sqrt (sub_nonneg.mpr a.property.2)]
    linarith
  | @shot t miss hit hm hh =>
    have mP := accept_mem hp miss
    have mR := accept_mem hr miss
    have hP := accept_mem hp hit
    have hR := accept_mem hr hit
    have plus := merge (sub_nonneg.mpr hp.2) hp.1 (sub_nonneg.mpr hr.2) hr.1 mP.1 hP.1 mR.1 hR.1
    have minus := merge (sub_nonneg.mpr hp.2) hp.1 (sub_nonneg.mpr hr.2) hr.1
      (sub_nonneg.mpr mP.2) (sub_nonneg.mpr hP.2) (sub_nonneg.mpr mR.2) (sub_nonneg.mpr hR.2)
    have off (z a b : ℝ) : 1-((1-z)*a + z*b) = (1-z)*(1-a)+z*(1-b) := by ring
    have hm' := mul_le_mul_of_nonneg_left hm (show 0≤Real.sqrt (1-p)*Real.sqrt (1-r) by positivity)
    have hh' := mul_le_mul_of_nonneg_left hh (show 0≤Real.sqrt p*Real.sqrt r by positivity)
    rw [pow_succ]
    unfold affinity at hm' hh' ⊢
    simp only [ShotTest.accept,off]
    linarith only [hm',hh',plus,minus]

theorem classical_bound {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    {t : ℕ} (test : ShotTest t) (yes : 2/3 ≤ test.accept p) (no : test.accept r ≤ 1/3) :
    cross p r ^ 2 ≤ 9*t*(p-r)^2 := by
  apply from_overlap hp hr
  have first := transcript_affinity hp hr test
  have powSq := pow_le_pow_left₀ (by unfold affinity; positivity) first 2
  have order : (1:ℝ)/3 ≤ test.accept p-test.accept r := by linarith only [yes,no]
  have diffSq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/3) order 2
  rw [← pow_mul, mul_comm t 2, pow_mul] at powSq
  linarith only [powSq,diffSq,binary_bias (accept_mem hp test) (accept_mem hr test)]

private def amp (p : ℝ) (b : Bool) := if b then Real.sqrt p else Real.sqrt (1-p)

theorem copies_inner (p r : ℝ) (t : ℕ) :
    ⟪copies r t, copies p t⟫_ℂ = ((affinity p r ^ t : ℝ) : ℂ) := by
  have scalars (u v : ℝ) : ⟪(u:ℂ),(v:ℂ)⟫_ℂ = ((v*u:ℝ):ℂ) := by simp [RCLike.inner_apply]
  rw [PiLp.inner_apply]
  change (∑ s : Fin t → Bool, ⟪((∏ i, amp r (s i) : ℝ):ℂ),((∏ i, amp p (s i) : ℝ):ℂ)⟫_ℂ) = _
  simp only [scalars, ← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (b : Bool) => amp p b * amp r b)]
  simp [Fintype.sum_bool,amp,affinity]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Independently supplied, clean square-root amplitudes with an arbitrary
common isometric processing operation and joint two-outcome projective test. -/
theorem collective_bound {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    {t : ℕ} (U : Register t →ₗᵢ[ℂ] E) (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (yes : 2/3 ≤ yesProbability S (U (copies p t))) (no : yesProbability S (U (copies r t)) ≤ 1/3) :
    cross p r ^ 2 ≤ 9*t*(p-r)^2 := by
  apply from_overlap hp hr
  have h := projective_bias_bound S (x := U (copies r t)) (y := U (copies p t))
    (by simp [copies_normalized hr]) (by simp [copies_normalized hp])
  rw [U.inner_map_map, copies_inner, Complex.norm_of_nonneg (by unfold affinity; positivity),
    ← pow_mul, mul_comm t 2, pow_mul] at h
  have order : (1:ℝ)/3 ≤ yesProbability S (U (copies p t)) - yesProbability S (U (copies r t)) := by
    linarith only [yes,no]
  linarith only [h,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/3) order 2]

/-- Retain just the hit count and apply the given decision rule at the end. -/
def countTest (f : ℕ → Probability) : (t : ℕ) → ℕ → ShotTest t
  | 0, s => .leaf (f s)
  | t+1, s => .shot (countTest f t s) (countTest f t (s+1))

private def score (miss : Bool) (a : ℝ) := if miss then 1-a else a

private theorem score_mix (miss : Bool) (p a b : ℝ) :
    score miss ((1-p)*a+p*b) = (1-p)*score miss a + p*score miss b := by
  cases miss <;> simp [score]
  ring

/-- Propagate a quadratic pointwise majorant of an error indicator through
the binomial count recurrence. The variance term is exactly t p(1−p). -/
private theorem second_moment {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (f : ℕ → Probability)
    (miss : Bool) (d center : ℝ) (majorant : ∀ j : ℕ, d^2 * score miss (f j) ≤ ((j:ℝ)-center)^2)
    (t s : ℕ) : d^2*score miss ((countTest f t s).accept p) ≤
      t*p*(1-p) + ((s:ℝ)+t*p-center)^2 := by
  induction t generalizing s with
  | zero => simpa [countTest,ShotTest.accept] using majorant s
  | succ t ih =>
    rw [countTest,ShotTest.accept,score_mix]
    calc
      _ = (1-p)*(d^2*score miss ((countTest f t s).accept p)) +
          p*(d^2*score miss ((countTest f t (s+1)).accept p)) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ih s) (sub_nonneg.mpr hp.2))
        (mul_le_mul_of_nonneg_left (ih (s+1)) hp.1)
      _ = _ := by push_cast; ring

def cutoff (level : ℝ) (j : ℕ) : Probability :=
  ⟨if level≤(j:ℝ) then 1 else 0, by split <;> simp⟩

/-- The deterministic midpoint test attains the same variance-over-gap-squared
rate, up to a constant factor, by observing ordinary flags. -/
theorem threshold_suffices {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (order : r<p) (t : ℕ) (enough : 12*p*(1-r) ≤ t*(p-r)^2) :
    let test := countTest (cutoff (t*(p+r)/2)) t 0
    2/3 ≤ test.accept p ∧ test.accept r ≤ 1/3 := by
  let d := (t:ℝ)*(p-r)/2
  let level := (t:ℝ)*(p+r)/2
  have pos_p := lt_of_le_of_lt hr.1 order
  have pos_m := sub_pos.mpr (lt_of_lt_of_le order hp.2)
  have tpos : (0:ℝ)<t := by
    have strict : 0 < (t:ℝ)*(p-r)^2 := (mul_pos (mul_pos (by norm_num) pos_p) pos_m).trans_le enough
    exact pos_of_mul_pos_left strict (sq_nonneg _)
  have dpos : 0<d := div_pos (mul_pos tpos (sub_pos.mpr order)) (by norm_num)
  have left (j : ℕ) : d^2*score true (cutoff level j) ≤ ((j:ℝ)-t*p)^2 := by
    by_cases h : level≤j
    · simp [score,cutoff,h,sq_nonneg]
    · have far : d ≤ t*p-j := by dsimp [d,level] at *; linarith only [not_le.mp h]
      calc
        _ = d^2 := by simp [score,cutoff,h]
        _ ≤ ((t:ℝ)*p-j)^2 := pow_le_pow_left₀ dpos.le far 2
        _ = _ := by ring
  have right (j : ℕ) : d^2*score false (cutoff level j) ≤ ((j:ℝ)-t*r)^2 := by
    by_cases h : level≤j
    · have far : d ≤ j-t*r := by dsimp [d,level] at *; linarith only [h]
      simpa [score,cutoff,h] using pow_le_pow_left₀ dpos.le far 2
    · simp [score,cutoff,h,sq_nonneg]
  have miss := second_moment hp _ true d (t*p) left t 0
  have hit := second_moment hr _ false d (t*r) right t 0
  simp only [score, if_true, if_false, Nat.cast_zero, zero_add, sub_self, zero_pow (by decide : 2≠0), add_zero] at miss hit
  have upper : (t:ℝ)*p*(1-r) ≤ d^2/3 := by
    have mul := mul_le_mul_of_nonneg_left enough (show 0 ≤ (t:ℝ)/12 by positivity)
    dsimp [d]
    linarith only [mul]
  have vm := mul_le_mul_of_nonneg_left (show 1-p ≤ 1-r by linarith only [order]) (mul_nonneg tpos.le hp.1)
  have vh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left order.le tpos.le) pos_m.le
  have cancel (v : ℝ) (hv : d^2*v ≤ d^2/3) : v ≤ 1/3 :=
    (mul_le_mul_left (sq_pos_of_pos dpos)).mp (by linarith only [hv])
  have low := cancel _ (miss.trans (vm.trans upper))
  exact ⟨by change 2/3 ≤ (countTest (cutoff level) t 0).accept p; linarith only [low],
    cancel _ (hit.trans (vh.trans upper))⟩

/-- The denominator and numerator count equal-probability tickets of an actual
hot-chain proposal. pin=false fixes equal endpoints. -/
def tickets (n q : ℕ) := 2^n * q^(n+1)
def hits (n q : ℕ) (pin : Bool) := HotReadout.numerator (HotChain.energy n pin false) (n+1) q
def flag (n q : ℕ) (pin : Bool) : ℝ := (HotChain.bias n pin (HotReadout.fugacity q) : ℚ)

theorem flag_thermal (n q : ℕ) (pin : Bool) :
    flag n q pin = HotChain.bias n pin (HotReadout.fugacity q : ℝ) := by
  unfold flag HotChain.bias HotChain.partition
  push_cast
  rfl

private theorem flag_mem (n q : ℕ) (hq : 0<q) (pin : Bool) : flag n q pin ∈ Set.Icc (0:ℝ) 1 := by
  rw [flag_thermal]
  obtain ⟨lo,hi⟩ := HotReadout.fugacity_mem hq
  exact HotChain.bias_mem n pin ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

theorem flag_eq (n q : ℕ) (hq : 0<q) (pin : Bool) : flag n q pin = hits n q pin / (tickets n q:ℝ) := by
  unfold flag tickets hits
  have h := congrArg (fun u : ℚ => (u:ℝ)) (HotChain.bias_ticket_ratio n q hq pin)
  push_cast at h ⊢
  exact h

theorem flag_gap (n q : ℕ) (hq : 0<q) : flag n q false - flag n q true = 1 / (tickets n q:ℝ) := by
  unfold flag tickets
  have h := congrArg (fun u : ℚ => (u:ℝ)) (HotChain.hot_bias_gap n q hq)
  push_cast at h ⊢
  exact h

private theorem scaling (n q : ℕ) (hq : 0<q) :
    flag n q false*(1-flag n q true)*(tickets n q:ℝ)^2 = (hits n q false*(tickets n q-hits n q true):ℕ) ∧
    (flag n q false-flag n q true)^2*(tickets n q:ℝ)^2 = 1 := by
  let D := tickets n q
  have d : (0:ℝ) < D := by dsimp [D,tickets]; positivity
  have cap := (flag_mem n q hq true).2
  rw [flag_eq n q hq true, div_le_one d] at cap
  have hc : hits n q true ≤ D := by exact_mod_cast cap
  have one (pin : Bool) : flag n q pin*(D:ℝ) = hits n q pin := by
    rw [flag_eq n q hq pin]
    exact div_mul_cancel₀ _ d.ne'
  constructor
  · change flag n q false*(1-flag n q true)*(D:ℝ)^2 = _
    calc
      _ = (flag n q false*D)*((D:ℝ)-flag n q true*D) := by ring
      _ = _ := by rw [one,one,Nat.cast_mul,Nat.cast_sub hc]
  · rw [←mul_pow,flag_gap n q hq,div_mul_cancel₀ 1 d.ne',one_pow]

private theorem ticket_bound (n q t : ℕ) (hq : 0<q)
    (h : cross (flag n q false) (flag n q true)^2 ≤ 9*t*(flag n q false - flag n q true)^2) :
    hits n q false * (tickets n q - hits n q true) ≤ 9*t := by
  have scaled := mul_le_mul_of_nonneg_right
    ((variance_le_cross (flag_mem n q hq false) (flag_mem n q hq true)).trans h) (sq_nonneg (tickets n q:ℝ))
  rw [(scaling n q hq).1, mul_assoc, (scaling n q hq).2,mul_one] at scaled
  exact_mod_cast scaled

theorem chain_threshold (n q t : ℕ) (hq : 0<q)
    (enough : 12*(hits n q false*(tickets n q-hits n q true)) ≤ t) :
    let test := countTest (cutoff (t*(flag n q false+flag n q true)/2)) t 0
    2/3 ≤ test.accept (flag n q false) ∧ test.accept (flag n q true) ≤ 1/3 := by
  have d : (0:ℝ)<tickets n q := by unfold tickets; positivity
  have order : flag n q true < flag n q false := sub_pos.mp (by rw [flag_gap n q hq]; positivity)
  apply threshold_suffices (flag_mem n q hq false) (flag_mem n q hq true) order
  apply (mul_le_mul_right (sq_pos_of_pos d)).mp
  calc
    _ = 12*(((hits n q false*(tickets n q-hits n q true)):ℕ):ℝ) := by rw [← (scaling n q hq).1]; ring
    _ ≤ (t:ℝ) := by exact_mod_cast enough
    _ = _ := by rw [mul_assoc,(scaling n q hq).2,mul_one]

/-- The chain's cutoff can be applied by comparing ordinary integers. -/
theorem cutoff_by_tickets (n q t j : ℕ) (hq : 0<q) :
    t*(flag n q false+flag n q true)/2 ≤ j ↔
      t*(hits n q false+hits n q true) ≤ 2*tickets n q*j := by
  let D := tickets n q
  have d : 0<(D:ℝ) := by dsimp [D,tickets]; positivity
  rw [flag_eq n q hq false,flag_eq n q hq true,←add_div,←mul_div_assoc,div_div,
    div_le_iff₀ (mul_pos d (by norm_num))]
  exact_mod_cast (show (t:ℝ)*(hits n q false+hits n q true) ≤ j*(D*2) ↔
    t*(hits n q false+hits n q true) ≤ 2*(D:ℝ)*j by ring_nf)

theorem classical_chain (n q : ℕ) (hq : 0<q) {t : ℕ} (test : ShotTest t)
    (yes : 2/3 ≤ test.accept (flag n q false)) (no : test.accept (flag n q true) ≤ 1/3) :
    hits n q false * (tickets n q - hits n q true) ≤ 9*t :=
  ticket_bound n q t hq (classical_bound (flag_mem n q hq false) (flag_mem n q hq true) test yes no)

theorem collective_chain (n q : ℕ) (hq : 0<q) {t : ℕ}
    (U : Register t →ₗᵢ[ℂ] E) (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (yes : 2/3 ≤ yesProbability S (U (copies (flag n q false) t)))
    (no : yesProbability S (U (copies (flag n q true) t)) ≤ 1/3) :
    hits n q false * (tickets n q - hits n q true) ≤ 9*t :=
  ticket_bound n q t hq (collective_bound (flag_mem n q hq false) (flag_mem n q hq true) U S yes no)

/-- Both measurement models above therefore require at least this many
shots. The bases 2q and 2q−1 enter from the two transfer eigenvalues
after clearing the radix. -/
theorem explicit_budget (n q t : ℕ) (hq : 0<q)
    (h : hits n q false * (tickets n q - hits n q true) ≤ 9*t) :
    (2*q-1)^(n+1)*(2*q)^n ≤ 36*t := by
  let A := hits n q false
  let B := hits n q true
  let D := tickets n q
  let k := 2*q-1
  have unit : A=B+1 := HotChain.unit_numerator_gap n q hq
  have exactPair := HotChain.raw_numerators n q hq
  have aa : A=(k^(n+1)+1)/2 := congrArg Prod.fst exactPair
  have bb : B=k^(n+1)/2 := congrArg Prod.snd exactPair
  have total : A+B=k^(n+1) := by omega
  have size : (2*q)^(n+1)=2*D := by simp only [mul_pow, D, tickets, pow_succ (2:ℕ)]; ring
  have step : k+1=2*q := by dsimp [k]; omega
  have reserve : k^(n+1)+(2*q)^n ≤ (2*q)^(n+1) := by
    rw [pow_succ k, pow_succ (2*q)]
    calc
      _ ≤ (2*q)^n*k+(2*q)^n := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_right k (Nat.pow_le_pow_left (Nat.sub_le ..) n)) _
      _ = _ := by rw [← Nat.mul_succ]; exact congrArg ((2*q)^n * ·) step
  rw [size] at reserve
  have lo: k^(n+1) ≤ 2*A := by omega
  have hi : (2*q)^n ≤ 2*(D-B) := by omega
  calc
    _ ≤ (2*A)*(2*(D-B)) := Nat.mul_le_mul lo hi
    _ = 4*(A*(D-B)) := by ring
    _ ≤ 4*(9*t) := Nat.mul_le_mul_left 4 h
    _ = _ := by ring

theorem radix_two (n t : ℕ) (h : hits n 2 false * (tickets n 2 - hits n 2 true) ≤ 9*t) :
    12^n ≤ 12*t := by
  have b := explicit_budget n 2 t (by decide) h
  change 3^(n+1)*4^n ≤ 36*t at b
  have eq : 3^(n+1)*4^n = 3*12^n := by
    rw [show (12:ℕ)=3*4 by decide, mul_pow, pow_succ]; ring
  rw [eq] at b
  omega

theorem cold_rate (n : ℕ) : hits n 1 false * (tickets n 1 - hits n 1 true) = 2^n := by
  have h := HotChain.raw_numerators n 1 (by decide)
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  change hits n 1 false = _ at a
  change hits n 1 true = _ at b
  norm_num at a b
  simp [a,b,tickets]

end
end PhysicalPnp.ThermalShotNoise
