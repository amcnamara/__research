import PhysicalPnp.QuantumReadout

/-! Coherent equality queries on a public address register with arbitrary
complex work space. The sum, over all marked addresses, of squared
amplitudes on the correct final answer is at most (2t+1)^2 after t queries.
This is the hybrid argument of Bennett, Bernstein, Brassard and Vazirani,
https://arxiv.org/abs/quant-ph/9701001, in an aggregate norm. -/

namespace PhysicalPnp.QuantumSearchHybrid

noncomputable section

variable {X K : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev State (X K : Type*) := PiLp 2 (fun _ : X=>K)

def pack {I H : Type*} (f : I→H) : State I H := (WithLp.equiv 2 _).symm f

def rss {I : Type*} [Fintype I] (f : I→ℝ) : ℝ := ‖pack f‖

private theorem rss_sq {I : Type*} [Fintype I] (f : I→ℝ) : rss f^2=∑i,f i^2 := by
  rw [rss,PiLp.norm_sq_eq_of_L2]
  simp [pack,Real.norm_eq_abs,sq_abs]

private theorem rss_le {I : Type*} [Fintype I] {f g : I→ℝ} (positive : ∀i,0≤f i)
    (each : ∀i,f i≤g i) : rss f≤rss g := by
  have sq : rss f^2≤rss g^2 := by
    rw [rss_sq,rss_sq]
    exact Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (positive i) (each i) 2)
  have nonnegative : 0≤rss g := norm_nonneg _
  nlinarith

private theorem rss_add {I : Type*} [Fintype I] (f g : I→ℝ) :
    rss (fun i=>f i+g i)≤rss f+rss g := norm_add_le (pack f) (pack g)

omit [DecidableEq X] [InnerProductSpace ℂ K] in
private theorem vector_norm (v : State X K) : rss (fun i=>‖v i‖)=‖v‖ := by
  have eq : rss (fun i=>‖v i‖)^2=‖v‖^2 := (rss_sq _).trans (PiLp.norm_sq_eq_of_L2 _ v).symm
  have nonnegative : 0≤rss (fun i=>‖v i‖) := norm_nonneg _
  nlinarith only [eq,nonnegative,norm_nonneg v]

private theorem rss_double {I : Type*} [Fintype I] (f : I→ℝ) :
    rss (fun i=>2*f i)=2*rss f := by
  change ‖(2:ℝ) • pack f‖=(2:ℝ)*‖pack f‖
  rw [norm_smul]; norm_num

def flip (i : X) (v : State X K) : State X K := pack fun j=>if j=i then -(v j) else v j

omit [InnerProductSpace ℂ K] in
private theorem flip_isometry (i : X) (u v : State X K) : ‖flip i u-flip i v‖=‖u-v‖ := by
  have eq : ‖flip i u-flip i v‖^2=‖u-v‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro j _
    change ‖(if j=i then -(u j) else u j)-(if j=i then -(v j) else v j)‖^2=‖u j-v j‖^2
    by_cases h : j=i
    · rw [if_pos h,if_pos h,show -(u j) - -(v j) = -(u j - v j) by abel,norm_neg]
    · rw [if_neg h,if_neg h]
  nlinarith only [eq,norm_nonneg (flip i u-flip i v),norm_nonneg (u-v)]

private theorem flip_change (i : X) (v : State X K) : ‖flip i v-v‖=2*‖v i‖ := by
  have atSelf : ‖-(v i)-v i‖=2*‖v i‖ := by
    rw [show -(v i)-v i=-(2:ℂ) • v i by rw [neg_smul,two_smul]; abel,norm_smul]
    norm_num
  have eq : ‖flip i v-v‖^2=(2*‖v i‖)^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Finset.sum_eq_single i]
    · simpa [flip,pack] using atSelf
    · intro j _ diff
      simp [flip,pack,diff]
    · simp
  nlinarith only [eq,norm_nonneg (flip i v-v),norm_nonneg (v i)]

structure Reader (X K : Type*) [Fintype X] [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  start : State X K
  unit : ‖start‖=1
  step : ℕ → State X K →ₗᵢ[ℂ] State X K

def run (r : Reader X K) (marked : Option X) : ℕ→State X K
  | 0 => r.start
  | t+1 =>
    let previous := run r marked t
    r.step t (match marked with | none=>previous | some i=>flip i previous)

theorem normalized (r : Reader X K) (marked : Option X) (t : ℕ) : ‖run r marked t‖=1 := by
  induction t with
  | zero => exact r.unit
  | succ t ih =>
    cases marked with
    | none => simpa only [run,LinearIsometry.norm_map] using ih
    | some i =>
      have z : flip i (0 : State X K)=0 := by ext j; simp [flip,pack]
      have same := flip_isometry i (run r (some i) t) 0
      simpa only [run,LinearIsometry.norm_map,z,sub_zero,ih] using same

private theorem reference (r : Reader X K) (t : ℕ) : ‖run r none t‖=1 := by
  induction t with
  | zero => exact r.unit
  | succ t ih => simpa only [run,LinearIsometry.norm_map] using ih

def distance (r : Reader X K) (t : ℕ) (i : X) := ‖run r (some i) t - run r none t‖

private theorem one_query (r : Reader X K) (t : ℕ) (i : X) :
    distance r (t+1) i≤distance r t i + 2*‖run r none t i‖ := by
  let u := run r (some i) t
  let v := run r none t
  change ‖r.step t (flip i u)-r.step t v‖≤‖u-v‖+2*‖v i‖
  rw [←map_sub,LinearIsometry.norm_map,←flip_isometry i u v,←flip_change i v]
  simpa only [dist_eq_norm] using dist_triangle (flip i u) (flip i v) v

theorem hybrid (r : Reader X K) (t : ℕ) : rss (distance r t)≤2*(t:ℝ) := by
  induction t with
  | zero =>
    have z : distance r 0=fun _=>0 := funext (fun i=>by simp [distance,run])
    rw [z]
    change ‖(0 : State X ℝ)‖≤_
    simp
  | succ t ih =>
    calc
      _ ≤ rss (fun i=>distance r t i+2*‖run r none t i‖) :=
        rss_le (fun _=>norm_nonneg _) (one_query r t)
      _ ≤ rss (distance r t)+rss (fun i=>2*‖run r none t i‖) := rss_add _ _
      _ ≤ 2*((t+1:ℕ):ℝ) := by rw [rss_double,vector_norm,reference]; push_cast; linarith

/-- Measure the address register and ignore the entire remaining workspace. -/
def success (r : Reader X K) (t : ℕ) (i : X) := ‖run r (some i) t i‖^2

theorem aggregate (r : Reader X K) (t : ℕ) : (∑i,success r t i)≤(2*(t:ℝ)+1)^2 := by
  let finalAmp := fun i=>‖run r (some i) t i‖
  have close (i : X) : finalAmp i≤distance r t i+‖run r none t i‖ := by
    have bound := dist_triangle (run r (some i) t i) (run r none t i) 0
    simp only [dist_eq_norm,sub_zero] at bound
    have one := PiLp.norm_apply_le (run r (some i) t - run r none t) i
    change ‖run r (some i) t i-run r none t i‖≤distance r t i at one
    simpa only [sub_zero] using bound.trans (add_le_add_right one _)
  have total : rss finalAmp≤2*(t:ℝ)+1 := calc
    _≤rss (fun i=>distance r t i+‖run r none t i‖) := rss_le (fun _=>norm_nonneg _) close
    _≤rss (distance r t)+rss (fun i=>‖run r none t i‖) := rss_add _ _
    _≤_ := by rw [vector_norm,reference]; exact add_le_add_right (hybrid r t) _
  have sq := pow_le_pow_left₀ (norm_nonneg (pack finalAmp)) total 2
  change rss finalAmp^2≤_ at sq
  rw [rss_sq] at sq
  exact sq

end
end PhysicalPnp.QuantumSearchHybrid
