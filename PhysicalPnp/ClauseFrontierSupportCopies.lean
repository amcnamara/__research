import PhysicalPnp.VerifierMaskFlagStability

/-! Copies of a visible diagonal Boolean system. The NO sector always
returns true. In the YES sector the false outcome has probability `p`.
The two-outcome joint effect is fixed across the two sectors. -/
namespace PhysicalPnp.ClauseFrontierSupportCopies

open scoped BigOperators
open Precision (Probability)
open FixedSearchFingerprint (Effect)
open VerifierMaskFlagMeasurement (Transcript qubit probability probability_eq response fromResponse
  weight chance chooseHit allQuiet)

noncomputable section

/-- Complementing every basis label exchanges a rare false with a rare true. -/
def swap (r : ℕ) : Transcript r ≃ Transcript r where
  toFun u i := !u i
  invFun u i := !u i
  left_inv u := funext fun i=>Bool.not_not (u i)
  right_inv u := funext fun i=>Bool.not_not (u i)

private theorem swapped_weight (r : ℕ) (p : ℝ) (u : Transcript r) :
    weight (1-p) (swap r u)=weight p u := by
  unfold weight
  apply Finset.prod_congr rfl
  intro i _
  change chance (1-p) (!u i)=chance p (u i)
  cases u i <;> simp [chance]

/-- A classical response may take any value in [0,1] on each complete record.
Here the parameter is the probability that a single visible bit is false. -/
def accept (f : Transcript r→Probability) (p : ℝ) :=
  ∑ u,weight (1-p) u*(f u).val

/-- The diagonal response of an arbitrary collective quantum effect reproduces
its full tensor-product Born probability on the two diagonal populations. -/
theorem born (E : Effect (Transcript r)) (p : ℝ) :
    probability E (qubit (1-p))=accept (response E) p := probability_eq ..

private theorem diagonal_response (f : Transcript r→Probability) (u : Transcript r) :
    response (fromResponse f) u=f u := by
  apply Subtype.ext
  simp [response,fromResponse]

/-- A positive diagonal effect with the response of the original measurement
on the record obtained by exchanging true and false. -/
def reflect (E : Effect (Transcript r)) := fromResponse (fun u=>response E (swap r u))

theorem reflect_rate (E : Effect (Transcript r)) (p : ℝ) :
    probability (reflect E) (qubit p)=probability E (qubit (1-p)) := by
  simp only [probability_eq,reflect,diagonal_response]
  calc
    _ = ∑ u : Transcript r,weight (1-p) (swap r u)*(response E (swap r u)).val :=
      Finset.sum_congr rfl (fun u _=>by rw [swapped_weight])
    _ = _ := (swap r).sum_comp (fun u=>weight (1-p) u*(response E u).val)

theorem quantum_bias (E : Effect (Transcript r)) (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) :
    |probability E (qubit (1-p))-probability E (qubit 1)|≤1-(1-p)^r := by
  simpa only [reflect_rate,sub_zero] using VerifierMaskFlagMeasurement.quiet_distance_exact (reflect E) p hp

theorem classical_bias (f : Transcript r→Probability) (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) :
    |accept f p-accept f 0|≤1-(1-p)^r := by
  simpa only [accept,sub_zero,probability_eq,diagonal_response] using quantum_bias (fromResponse f) p hp

/-- On an all-true record return the chosen acceptance probability. Every
other record contains a false observation and is accepted with certainty. -/
def detector (r : ℕ) (fallback : Probability) : Effect (Transcript r) :=
  reflect (fromResponse (chooseHit fallback))

theorem detector_response (r : ℕ) (fallback : Probability) (u : Transcript r) :
    (response (detector r fallback) u).val=if ∀i,u i=true then fallback.val else 1 := by
  have quiet : swap r u=allQuiet r ↔ ∀i,u i=true := by
    constructor
    · intro h i
      have bit := congrFun h i
      change (!u i)=false at bit
      simpa using bit
    · intro h
      funext i
      change (!u i)=false
      simp [h i]
  simp only [detector,reflect,diagonal_response,chooseHit,quiet]
  split <;> rfl

theorem detector_rate (r : ℕ) (fallback : Probability) (p : ℝ) :
    probability (detector r fallback) (qubit (1-p))=1-(1-p)^r*(1-fallback.val) := by
  simp [detector,reflect_rate,VerifierMaskFlagMeasurement.optimal_rate]

/-- The measurement that accepts exactly when any copy is false attains the
optimal bias, also on the sole empty transcript when there are zero copies. -/
def anyFalse (r : ℕ) := detector r ⟨0,by simp⟩

theorem anyFalse_rate (r : ℕ) (p : ℝ) :
    probability (anyFalse r) (qubit (1-p))=1-(1-p)^r := by simp [anyFalse,detector_rate]

theorem bias_attained (r : ℕ) (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) :
    |probability (anyFalse r) (qubit (1-p))-probability (anyFalse r) (qubit 1)|=1-(1-p)^r := by
  have no : probability (anyFalse r) (qubit 1)=0 := by simpa using anyFalse_rate r 0
  rw [anyFalse_rate,no,sub_zero,abs_of_nonneg]
  exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith only [hp.1]))

/-- The exact feasibility condition allows randomization on all-true records.
A false-alarm rate of one third is attained by the displayed detector. -/
theorem quantum_iff (r : ℕ) (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) :
    (∃E : Effect (Transcript r), probability E (qubit 1)≤1/3 ∧
      2/3≤probability E (qubit (1-p))) ↔ (1-p)^r≤1/2 := by
  constructor
  · rintro ⟨E,no,yes⟩
    exact (VerifierMaskFlagMeasurement.feasible_iff r p hp).mp
      ⟨reflect E,by simpa only [reflect_rate,sub_zero] using no,by rwa [reflect_rate]⟩
  · intro mass
    let a : Probability:=⟨1/3,by norm_num [Set.mem_Icc]⟩
    refine ⟨detector r a,?_,?_⟩
    · have rate:=detector_rate r a 0
      norm_num [a] at rate ⊢
      exact rate.le
    · rw [detector_rate]
      dsimp only [a]
      linarith

theorem classical_iff (r : ℕ) (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) :
    (∃f : Transcript r→Probability,accept f 0≤1/3 ∧ 2/3≤accept f p) ↔ (1-p)^r≤1/2 := by
  rw [←quantum_iff r p hp]
  constructor
  · rintro ⟨f,no,yes⟩
    refine ⟨fromResponse f,?_,?_⟩
    · simpa only [probability_eq,diagonal_response,accept,sub_zero] using no
    · simpa only [probability_eq,diagonal_response,accept] using yes
  · rintro ⟨E,no,yes⟩
    exact ⟨response E,by simpa only [accept,sub_zero,probability_eq] using no,by rwa [←born]⟩

/-- One rare false configuration and `2^n` true configurations. -/
def rare (n : ℕ) : ℝ := 1/((2:ℝ)^n+1)

theorem rare_mem (n : ℕ) : rare n∈Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold rare; positivity
  · unfold rare
    apply (div_le_one (by positivity)).mpr
    linarith only [show 0≤(2:ℝ)^n by positivity]

theorem true_mass (n : ℕ) : 1-rare n=2^n/((2:ℝ)^n+1) := by
  unfold rare
  field_simp

/-- A reliable decision changes its rate enough that at least half the
YES transcript mass must contain a false bit. -/
theorem quantum_budget (n : ℕ) (E : Effect (Transcript r))
    (no : probability E (qubit 1)≤1/3)
    (yes : 2/3≤probability E (qubit (1-rare n))) : 2^n+1≤2*r := by
  have miss := (quantum_iff r (rare n) (rare_mem n)).mp ⟨E,no,yes⟩
  have seen := VerifierMaskFlagMeasurement.hit_probability_le r (rare n) (rare_mem n)
  have needed : 1/2≤(r:ℝ)*rare n := by linarith
  rw [rare,mul_one_div] at needed
  have scaled := (le_div_iff₀ (by positivity : (0:ℝ)<2^n+1)).mp needed
  exact_mod_cast (show (2:ℝ)^n+1≤2*(r:ℝ) by linarith only [scaled])

theorem three_budget (n : ℕ) (E : Effect (Transcript r))
    (no : probability E (qubit 1)≤1/3)
    (yes : 2/3≤probability E (qubit (1-rare n))) : 2^n+1≤3*r := by
  have := quantum_budget n E no yes
  omega

/-- `2^n` copies suffice: Bernoulli's inequality gives
`(1+1/2^n)^(2^n) ≥ 2`, the reciprocal of the all-true record mass. -/
theorem enough (n : ℕ) :
    ∃E : Effect (Transcript (2^n)),probability E (qubit 1)≤1/3 ∧
      2/3≤probability E (qubit (1-rare n)) := by
  apply (quantum_iff _ _ (rare_mem n)).mpr
  let M : ℝ:=2^n
  have pos : 0<M := by dsimp [M]; positivity
  have lower : -1≤(1:ℝ)+1/M := by linarith only [show 0≤1/M by positivity]
  have ber:=one_add_mul_sub_le_pow (a:=1+1/M) lower (2^n)
  have base : (1-rare n)*(1+1/M)=1 := by
    rw [true_mass]; change (M/(M+1))*(1+1/M)=1
    field_simp
  have boost : 2≤(1+1/M)^(2^n) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,add_sub_cancel_left,
      mul_one_div,show (2:ℝ)^n/M=1 from div_self pos.ne',one_add_one_eq_two] using ber
  have product : (1-rare n)^(2^n)*(1+1/M)^(2^n)=1 := by rw [←mul_pow,base,one_pow]
  have amplified:=mul_le_mul_of_nonneg_left boost (pow_nonneg (sub_nonneg.mpr (rare_mem n).2) (2^n))
  linarith only [product,amplified]

/-- With no copies the all-true record has probability one under both inputs. -/
theorem zero_copies (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) :
    ¬∃E : Effect (Transcript 0), probability E (qubit 1)≤1/3 ∧
      2/3≤probability E (qubit (1-p)) := by
  rw [quantum_iff 0 p hp]
  norm_num

end
end PhysicalPnp.ClauseFrontierSupportCopies
