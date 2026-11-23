import PhysicalPnp.HotSampling

/-! What a complete thermal configuration reveals, allowing an observer to select
the next experiment from the entire previous transcript. -/

namespace PhysicalPnp.ThermalObservations

open HotReadout HotSampling

variable {A I : Type*} [Fintype A] [Nonempty A]

private theorem zpos {q : ℕ} (hq : 1<q) : 0<fugacity q := by
  unfold fugacity
  exact div_pos (by exact_mod_cast (show 0<q-1 by omega)) (by exact_mod_cast (show 0<q by omega))

theorem thermal_mem (E : A → ℕ) {q : ℕ} (hq : 1<q) {g : A → ℚ}
    (hg : ∀ x, g x ∈ Set.Icc (0:ℚ) 1) : thermal E q g ∈ Set.Icc (0:ℚ) 1 := by
  have pos := Gibbs.partition_pos E (zpos hq)
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (pow_nonneg (zpos hq).le _) (hg x).1) pos.le
  · apply (div_le_iff₀ pos).mpr
    simpa only [one_mul,Gibbs.partition] using (Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset A)) =>
      mul_le_of_le_one_right (pow_nonneg (zpos hq).le (E x)) (hg x).2)

private theorem split (E : A → ℕ) {q : ℕ} (hq : 1<q) (g : A → ℚ) :
    uniform g = rate E q * thermal E q g + uniform (fun x => (1-fugacity q^E x)*g x) := by
  have hM : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hZ := (Gibbs.partition_pos E (zpos hq)).ne'
  simp only [uniform,rate,thermal,sub_mul,one_mul,Finset.sum_sub_distrib]
  unfold Gibbs.partition at hZ ⊢
  field_simp
  ring

/-- Total variation tested against every bounded randomized decision on the full configuration. -/
theorem full_sample_gap (E : A → ℕ) {q : ℕ} (hq : 1<q) {g : A → ℚ}
    (hg : ∀ x, g x ∈ Set.Icc (0:ℚ) 1) :
    |thermal E q g - uniform g| ≤ 1-rate E q := by
  have hZ := thermal_mem E hq hg
  have hz := fugacity_mem (Nat.zero_lt_of_lt hq)
  have rem (a : A) : 0 ≤ 1-fugacity q^E a := sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2)
  have lo : 0 ≤ uniform (fun a => (1-fugacity q^E a)*g a) := by
    rw [← uniform_const (S := A) 0]
    exact uniform_mono fun a => mul_nonneg (rem a) (hg a).1
  have hi := uniform_mono (fun a => mul_le_of_le_one_right (rem a) (hg a).2)
  have avg : uniform (fun a => 1-fugacity q^E a) = 1-rate E q := by
    have ne : (Fintype.card A:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [rate,uniform,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    field_simp
  rw [avg] at hi
  have miss := sub_nonneg.mpr (rate_mem E (Nat.zero_lt_of_lt hq)).2
  have p := split E hq g
  apply abs_le.mpr
  constructor
  · nlinarith only [lo,hi,p,mul_nonneg miss hZ.1]
  · nlinarith only [lo,p,mul_nonneg miss (sub_nonneg.mpr hZ.2)]

private theorem uniform_gap (f g : A → ℚ) (b : ℚ) (h : ∀ a, |f a-g a|≤b) :
    |uniform f-uniform g|≤b := by
  have sub : uniform f-uniform g = uniform (fun a => f a-g a) := by
    simp only [uniform,Finset.sum_sub_distrib,sub_div]
  rw [sub,abs_le]
  constructor
  · rw [← uniform_const (S := A) (-b)]
    exact uniform_mono fun a => (abs_le.mp (h a)).1
  · rw [← uniform_const (S := A) b]
    exact uniform_mono fun a => (abs_le.mp (h a)).2

/-- A protocol observes an entire independent configuration on every draw. Settings and
the ultimate randomized decision can depend on all spins in all previous configurations. -/
inductive Reader (A I : Type*) : ℕ → Type _
  | answer (p : Set.Icc (0:ℚ) 1) : Reader A I 0
  | sample {t} (setting : I) (next : A → Reader A I t) : Reader A I (t+1)

def Reader.accept (E : I → A → ℕ) (q : I → ℕ) : {t : ℕ} → Reader A I t → ℚ
  | _, .answer p => p.val
  | _, .sample i next => thermal (E i) (q i) (fun a => (next a).accept E q)

def Reader.unbiased : {t : ℕ} → Reader A I t → ℚ
  | _, .answer p => p.val
  | _, .sample _ next => uniform (fun a => (next a).unbiased)

theorem Reader.accept_mem (E : I → A → ℕ) (q : I → ℕ) (hq : ∀ i, 1<q i)
    {t : ℕ} (r : Reader A I t) : r.accept E q ∈ Set.Icc (0:ℚ) 1 := by
  induction r with
  | answer p => exact p.property
  | sample i next ih => exact thermal_mem (E i) (hq i) ih

theorem Reader.full_gap (E : I → A → ℕ) (q : I → ℕ) (hq : ∀ i, 1<q i)
    {δ : ℚ} (hot : ∀ i, 1-rate (E i) (q i) ≤ δ) {t : ℕ} (r : Reader A I t) :
    |r.accept E q-r.unbiased| ≤ t*δ := by
  induction r with
  | answer p => simp [accept,unbiased]
  | @sample t i next ih =>
    let f a := (next a).accept E q
    let g a := (next a).unbiased
    have draw := (full_sample_gap (E i) (hq i) (fun a => (next a).accept_mem E q hq)).trans (hot i)
    have tail := uniform_gap f g ((t:ℚ)*δ) ih
    have h := (abs_sub_le (thermal (E i) (q i) f) (uniform f) (uniform g)).trans (add_le_add draw tail)
    change |thermal (E i) (q i) f-uniform g| ≤ (t+1:ℕ)*δ
    exact h.trans_eq (by push_cast; ring)

/-- Even across different Hamiltonians chosen adaptively, full high-temperature
samples from either hidden alternative can be compared to the same uniform transcripts. -/
theorem full_shot_budget (E F : I → A → ℕ) (c d : I → ℕ) (w v : I → ℕ) (k : ℕ)
    (eb : ∀ i a, E i a ≤ c i) (fb : ∀ i a, F i a ≤ d i) {t : ℕ} (r : Reader A I t)
    (yes : 2/3 ≤ r.accept E (fun i => radix (w i) k (c i)))
    (no : r.accept F (fun i => radix (v i) k (d i)) ≤ 1/3) :
    2^k ≤ 3*t := by
  have pos (w C : ℕ) : 1<radix w k C := by
    unfold radix
    apply one_lt_pow₀ (by decide)
    unfold bits; omega
  have hE := r.full_gap E _ (fun i => pos (w i) (c i)) (fun i => calibrated_miss _ (eb i) (w i) k)
  have hF := r.full_gap F _ (fun i => pos (v i) (d i)) (fun i => calibrated_miss _ (fb i) (v i) k)
  have bound : (1:ℚ)/3 ≤ (t:ℚ) / 2^k := by
    rw [pow_succ, mul_one_div] at hE hF
    have lo := (abs_le.mp hE).2
    have hi := (abs_le.mp hF).1
    linarith [show (t:ℚ)/(2^k*2) + t/(2^k*2) = t/2^k by ring]
  have mult := (le_div_iff₀ (by positivity : 0<(2:ℚ)^k)).mp bound
  have final : (2:ℚ)^k ≤ 3*t := by linarith only [mult]
  exact_mod_cast final

end PhysicalPnp.ThermalObservations
