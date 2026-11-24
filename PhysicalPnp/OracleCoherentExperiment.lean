import PhysicalPnp.OraclePhysical
import PhysicalPnp.QuantumSearchHybrid
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! A coherent membership query on all finite words, with an XOR reply qubit
and an arbitrary entangled complex workspace. The register is an ℓ² direct
sum, so a single state can have nonzero amplitude at unbounded lengths.
The length budget is imposed only on pre-query states of the reference run.
The telescoping step follows the oracle hybrid method of Bennett, Bernstein,
Brassard and Vazirani, https://arxiv.org/abs/quant-ph/9701001. -/
namespace PhysicalPnp.OracleCoherentExperiment

open OraclePhysical (Oracle)
noncomputable section

abbrev Fiber (K : Type*) := QuantumSearchHybrid.State Bool K

abbrev State (K : Type*) [NormedAddCommGroup K] : Type _ := lp (fun _ : Word => Fiber K) 2

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private def complement : Bool ≃ Bool :=
  ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

private def reply (b : Bool) : Fiber K →ₗᵢ[ℂ] Fiber K :=
  if b then (LinearIsometryEquiv.piLpCongrLeft 2 ℂ K complement).toLinearIsometry
  else LinearIsometry.id

private def applyQuery (a : Oracle) (x : State K) : State K :=
  ⟨fun w => reply (a w) (x w), by
    apply memℓp_gen
    simpa only [LinearIsometry.norm_map] using (lp.memℓp x).summable (by norm_num)⟩

/-- The two amplitudes of the reply qubit exchange places exactly when the
memory bit is true. The word and all workspace labels stay fixed. -/
def query (a : Oracle) : State K →ₗᵢ[ℂ] State K where
  toFun := applyQuery a
  map_add' x y := lp.ext (funext fun w => (reply (a w)).map_add (x w) (y w))
  map_smul' c x := lp.ext (funext fun w => (reply (a w)).map_smul c (x w))
  norm_map' x := by
    change ‖applyQuery a x‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num) x]
    simp only [applyQuery, LinearIsometry.norm_map]

theorem query_apply (a : Oracle) (x : State K) (w : Word) (b : Bool) :
    query a x w b = x w (b ^^ a w) := by
  cases h : a w <;> cases b <;> simp [query, applyQuery, reply, h, complement] <;> rfl

theorem query_word_norm (a : Oracle) (x : State K) (w : Word) :
    ‖query a x w‖ = ‖x w‖ := (reply (a w)).norm_map _

theorem query_word_congr (a base : Oracle) (x : State K) (w : Word) (same : a w = base w) :
    query a x w = query base x w := by
  change reply (a w) (x w) = reply (base w) (x w)
  rw [same]

/-- Every finite partial sum of the nonnegative length expectation fits the
budget. This definition remains meaningful when the length moment diverges. -/
def MomentBound (x : State K) (E : ℝ) : Prop :=
  ∀ s : Finset Word, (∑ w ∈ s, (w.length : ℝ) * ‖x w‖^2) ≤ E

omit [InnerProductSpace ℂ K] in
theorem moment_iff (x : State K) (E : ℝ) :
    MomentBound x E ↔ Summable (fun w : Word => (w.length : ℝ) * ‖x w‖^2) ∧
      (∑' w : Word, (w.length : ℝ) * ‖x w‖^2) ≤ E := by
  have pos (w : Word) : 0 ≤ (w.length : ℝ) * ‖x w‖^2 := by positivity
  constructor
  · intro bound
    have has := summable_of_sum_le pos bound
    exact ⟨has, has.tsum_le_of_sum_le bound⟩
  · rintro ⟨has, bound⟩ s
    exact (has.sum_le_tsum s (fun w _ => pos w)).trans bound

omit [InnerProductSpace ℂ K] in
theorem moment_nonneg {x : State K} {E : ℝ} (h : MomentBound x E) : 0 ≤ E := by
  simpa using h ∅

omit [InnerProductSpace ℂ K] in
/-- A physical energy bound yields a length budget when the diagonal energy
at each address is at least a positive constant times its bit length. -/
theorem moment_of_energy (x : State K) (energy : Word → ℝ) (rate budget : ℝ)
    (positive : 0 < rate) (cost : ∀ w : Word, rate * w.length ≤ energy w)
    (paid : ∀ s : Finset Word, (∑ w ∈ s, energy w * ‖x w‖^2) ≤ budget) :
    MomentBound x (budget / rate) := by
  intro s
  apply (le_div_iff₀ positive).mpr
  rw [Finset.sum_mul]
  apply le_trans _ (paid s)
  apply Finset.sum_le_sum
  intro w _
  calc
    (w.length : ℝ) * ‖x w‖^2 * rate = (rate * w.length) * ‖x w‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (cost w) (sq_nonneg _)

def Agrees (B : ℕ) (a base : Oracle) : Prop := ∀ w : Word, w.length ≤ B → a w = base w

/-- Markov's inequality for the address length, followed by the maximal
two-unit change in a normalized reply block. -/
theorem one_query (B : ℕ) (a base : Oracle) (same : Agrees B a base)
    (x : State K) (E : ℝ) (bounded : MomentBound x E) :
    ‖query a x - query base x‖ ≤ 2 * Real.sqrt (E / (B + 1 : ℝ)) := by
  let d := query a x - query base x
  have denom : 0 < (B : ℝ) + 1 := by positivity
  have positive : 0 ≤ E / (B + 1 : ℝ) := div_nonneg (moment_nonneg bounded) denom.le
  have each (w : Word) :
      ‖d w‖^2 * (B + 1 : ℝ) ≤ 4 * ((w.length : ℝ) * ‖x w‖^2) := by
    change ‖reply (a w) (x w) - reply (base w) (x w)‖^2 * _ ≤ _
    by_cases short : w.length ≤ B
    · rw [same w short, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
      positivity
    · have len : (B : ℝ) + 1 ≤ w.length := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge short)
      have gap := norm_sub_le (reply (a w) (x w)) (reply (base w) (x w))
      simp only [LinearIsometry.norm_map] at gap
      have sq := pow_le_pow_left₀ (norm_nonneg _) gap 2
      calc
        _ ≤ (‖x w‖ + ‖x w‖)^2 * (B + 1 : ℝ) := mul_le_mul_of_nonneg_right sq denom.le
        _ ≤ (‖x w‖ + ‖x w‖)^2 * w.length := mul_le_mul_of_nonneg_left len (sq_nonneg _)
        _ = _ := by ring
  apply lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
  intro s
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [mul_pow, Real.sq_sqrt positive]
  have total := Finset.sum_le_sum (s := s) (fun w _ => each w)
  rw [← Finset.sum_mul, ← Finset.mul_sum] at total
  have paid := total.trans (mul_le_mul_of_nonneg_left (bounded s) (by norm_num))
  change (∑ w ∈ s, ‖d w‖^2) ≤ _
  rw [← mul_div_assoc]
  apply (le_div_iff₀ denom).mpr
  norm_num at paid ⊢
  exact paid

/-- Equality for hard support needs no approximation or expectation estimate. -/
theorem supported_query (B : ℕ) (a base : Oracle) (same : Agrees B a base)
    (x : State K) (support : ∀ w : Word, B < w.length → x w = 0) :
    query a x = query base x := by
  apply lp.ext
  funext w
  change reply (a w) (x w) = reply (base w) (x w)
  by_cases h : w.length ≤ B
  · rw [same w h]
  · rw [support w (lt_of_not_ge h), map_zero, map_zero]

structure Reader (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  start : State K
  unit : ‖start‖ = 1
  step : ℕ → State K →ₗᵢ[ℂ] State K

def run (r : Reader K) (a : Oracle) : ℕ → State K
  | 0 => r.start
  | t+1 => r.step t (query a (run r a t))

theorem normalized (r : Reader K) (a : Oracle) (t : ℕ) : ‖run r a t‖ = 1 := by
  induction t with
  | zero => exact r.unit
  | succ t ih => simpa only [run, LinearIsometry.norm_map] using ih

def Limited (r : Reader K) (base : Oracle) (T : ℕ) (E : ℝ) : Prop :=
  ∀ t < T, MomentBound (run r base t) E

/-- Only the reference run needs an address-length estimate. The compared run
may visit different states and have a larger length moment. -/
theorem hybrid (r : Reader K) (base a : Oracle) (B T : ℕ) (E : ℝ)
    (same : Agrees B a base) (limited : Limited r base T E) :
    ‖run r a T - run r base T‖ ≤ 2*T*Real.sqrt (E/(B+1:ℝ)) := by
  induction T with
  | zero => simp [run]
  | succ t ih =>
    have old := ih (fun i h => limited i (Nat.lt_succ_of_lt h))
    have last := one_query B a base same (run r base t) E (limited t (Nat.lt_succ_self t))
    rw [run, run, ← map_sub, LinearIsometry.norm_map]
    have tri := norm_sub_le_norm_sub_add_norm_sub (query a (run r a t))
      (query a (run r base t)) (query base (run r base t))
    rw [← map_sub, LinearIsometry.norm_map] at tri
    push_cast
    linarith

theorem exact_replay (r : Reader K) (base a : Oracle) (B T : ℕ) (same : Agrees B a base)
    (support : ∀ t < T, ∀ w : Word, B < w.length → run r base t w = 0) :
    run r a T = run r base T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [run, run, ih (fun i h => support i (Nat.lt_succ_of_lt h)),
      supported_query B a base same _ (support t (Nat.lt_succ_self t))]

end
end PhysicalPnp.OracleCoherentExperiment
