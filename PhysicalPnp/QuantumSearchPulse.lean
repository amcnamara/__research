import PhysicalPnp.QuantumSearchHybrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Fractional queries to a Boolean candidate predicate. A pulse of angle
θ multiplies each accepting address by exp(iθ); a common isometry follows
each pulse. The cost below counts the total displacement of the queried
phase. We apply the BBBV hybrid argument to finite pulse schedules.

Farhi and Gutmann studied the continuously driven marked-state Hamiltonian.
Cleve, Gottesman, Mosca, Somma and Yonge-Mallo described the relation
between fractional and continuous queries. The finite product proved here
models separated pulses and control operations.
https://arxiv.org/abs/quant-ph/9612026
https://arxiv.org/abs/0811.4428
https://arxiv.org/abs/quant-ph/9701001 -/
namespace PhysicalPnp.QuantumSearchPulse

open QuantumSearchHybrid (State pack rss)
open private rss_sq rss_le rss_add vector_norm from PhysicalPnp.QuantumSearchHybrid
noncomputable section

def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ)*Complex.I)

@[simp] theorem phase_norm (θ : ℝ) : ‖phase θ‖=1 := Complex.norm_exp_ofReal_mul_I _

def chord (θ : ℝ) : ℝ := ‖phase θ-1‖

theorem chord_sq (θ : ℝ) : chord θ^2=2-2*Real.cos θ := by
  rw [chord,Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm (phase θ), phase_norm]
  simp [phase,Complex.exp_ofReal_mul_I_re]
  ring

theorem chord_le_angle (θ : ℝ) : chord θ≤|θ| := by
  apply (abs_le_of_sq_le_sq' _ (abs_nonneg θ)).2
  rw [chord_sq,sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x:=θ)]

@[simp] theorem chord_pi : chord Real.pi=2 := by
  have h := chord_sq Real.pi
  rw [Real.cos_pi] at h
  have nonneg : 0≤chord Real.pi := norm_nonneg _
  nlinarith

def chordCost (θ : ℕ→ℝ) (t : ℕ) : ℝ := ∑ j∈Finset.range t,chord (θ j)
def action (θ : ℕ→ℝ) (t : ℕ) : ℝ := ∑ j∈Finset.range t,|θ j|

theorem chordCost_nonneg (θ : ℕ→ℝ) (t : ℕ) : 0≤chordCost θ t := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
theorem action_nonneg (θ : ℕ→ℝ) (t : ℕ) : 0≤action θ t := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
theorem chordCost_le_action (θ : ℕ→ℝ) (t : ℕ) : chordCost θ t≤action θ t := Finset.sum_le_sum (fun _ _=>chord_le_angle _)

variable {X K : Type*} [Fintype X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The predicate depends on the hidden input. The pulse angle and the
control maps are public for every possible predicate. -/
def pulse (mark : X→Bool) (θ : ℝ) : State X K→ₗᵢ[ℂ]State X K where
  toFun v := pack fun j=>if mark j then phase θ • v j else v j
  map_add' u v := by
    ext j
    cases h : mark j <;> simp [pack,h,PiLp.add_apply,smul_add]
  map_smul' c v := by
    ext j
    cases h : mark j <;> simp [pack,h,PiLp.smul_apply,smul_comm (phase θ) c]
  norm_map' v := by
    have sq : ‖pack (fun j=>if mark j then phase θ • v j else v j)‖^2=‖v‖^2 := by
      simp only [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl
      intro j _
      cases h : mark j <;> simp [pack,h,norm_smul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq

def empty : X→Bool := fun _=>false
def single [DecidableEq X] (i : X) : X→Bool := fun j=>decide (j=i)

@[simp] theorem pulse_empty (θ : ℝ) (v : State X K) : pulse empty θ v=v := by
  ext j
  rfl

theorem displacement [DecidableEq X] (i : X) (θ : ℝ) (v : State X K) :
    ‖pulse (single i) θ v-v‖=chord θ*‖v i‖ := by
  have localCost : ‖phase θ • v i-v i‖=chord θ*‖v i‖ := by
    rw [show phase θ • v i - v i = (phase θ-1) • v i by rw [sub_smul,one_smul],norm_smul]
    rfl
  have eq : ‖pulse (single i) θ v-v‖^2=(chord θ*‖v i‖)^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Finset.sum_eq_single i]
    · simpa [pulse,single,pack] using congrArg (fun a : ℝ=>a^2) localCost
    · intro j _ ne
      simp [pulse,single,pack,ne]
    · simp
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp eq

abbrev Controls (X K : Type*) [Fintype X] [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  ℕ → State X K →ₗᵢ[ℂ] State X K

def run (steps : Controls X K) (θ : ℕ→ℝ) (mark : X→Bool) : ℕ → State X K →ₗᵢ[ℂ] State X K
  | 0 => LinearIsometry.id
  | t+1 => (steps t).comp ((pulse mark (θ t)).comp (run steps θ mark t))

variable [DecidableEq X]

def distance (steps : Controls X K) (θ : ℕ→ℝ) (t : ℕ) (v : State X K) (i : X) :=
  ‖run steps θ (single i) t v-run steps θ empty t v‖

private theorem one_pulse (steps : Controls X K) (θ : ℕ→ℝ) (t : ℕ) (v : State X K) (i : X) :
    distance steps θ (t+1) v i≤distance steps θ t v i+chord (θ t)*‖run steps θ empty t v i‖ := by
  let P : State X K→ₗᵢ[ℂ]State X K := pulse (single i) (θ t)
  let u := run steps θ (single i) t v
  let w := run steps θ empty t v
  change ‖steps t (P u)-steps t (pulse empty (θ t) w)‖≤‖u-w‖+chord (θ t)*‖w i‖
  rw [pulse_empty,←map_sub,LinearIsometry.norm_map,←displacement,←P.norm_map (u-w),map_sub]
  simpa only [dist_eq_norm] using dist_triangle (P u) (P w) w

private theorem scale_rss {I : Type*} [Fintype I] (c : ℝ) (pos : 0≤c) (f : I→ℝ) :
    rss (fun i=>c*f i)=c*rss f := by
  change ‖c • pack f‖=c*‖pack f‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg pos]

/-- The sum is over all alternatives for the hidden marked address. -/
theorem hybrid (steps : Controls X K) (θ : ℕ→ℝ) (t : ℕ) (v : State X K) (unit : ‖v‖=1) :
    rss (distance steps θ t v)≤chordCost θ t := by
  induction t with
  | zero =>
    have zero : distance steps θ 0 v=fun _=>0 := funext fun i=>by simp [distance,run]
    rw [zero]
    change ‖(0 : State X ℝ)‖≤_
    simp [chordCost]
  | succ t ih =>
    calc
      _ ≤ rss (fun i=>distance steps θ t v i+chord (θ t)*‖run steps θ empty t v i‖) :=
        rss_le (fun _=>norm_nonneg _) (one_pulse steps θ t v)
      _ ≤ rss (distance steps θ t v)+rss (fun i=>chord (θ t)*‖run steps θ empty t v i‖) := rss_add _ _
      _ ≤ _ := by
        rw [scale_rss (chord (θ t)) (show 0≤chord (θ t) from norm_nonneg _)
          (fun i=>‖run steps θ empty t v i‖),vector_norm,LinearIsometry.norm_map,unit,mul_one,
          chordCost,Finset.sum_range_succ]
        exact add_le_add_right ih _

theorem squared_hybrid (steps : Controls X K) (θ : ℕ→ℝ) (t : ℕ) (v : State X K) (unit : ‖v‖=1) :
    (∑i,distance steps θ t v i^2)≤chordCost θ t^2 := by
  rw [←rss_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hybrid steps θ t v unit) 2

end
end PhysicalPnp.QuantumSearchPulse
