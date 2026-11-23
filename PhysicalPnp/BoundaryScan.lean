import PhysicalPnp.VerifierScheduledDefects
import Mathlib.Data.Complex.ExponentialBounds

/-! A necessary change in a patch majority bounds early success under random
site selection. The stopped exponential moment counts visits before the
threshold without a union bound over update times. -/

namespace PhysicalPnp.BoundaryScan

open GibbsBarrier (Kernel average hit)
open GibbsSingleSpin (Law)
open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (State order energy)
open IsingImprovement (reference)
open IsingPatchLayout (Spin Side)
open VerifierScheduledDefects (Better guard)

noncomputable section

def uniform (V : Type*) [Fintype V] [Nonempty V] : Law V where
  p _ := 1/(Fintype.card V : ℝ)
  nonneg _ := by positivity
  total := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

variable {α V : Type*} [Fintype α] [DecidableEq V]

private theorem average_scale (K : Kernel α) (a : ℝ) (f : α → ℝ) (x : α) :
    average K (fun y => a*f y) x = a*average K f x := by
  simp only [average,Finset.mul_sum,mul_left_comm a]

/-- A first hit by time t forces a threshold crossing in the stopped moment. -/
theorem hit_moment (K : Kernel α) (goal : α → Prop) [DecidablePred goal] (f : α → ℝ)
    (R a : ℝ) (fpos : ∀ x, 0≤f x) (large : 1≤a) (needed : ∀ x, goal x → R≤f x)
    (step : ∀ x, average K f x≤a*f x) (t : ℕ) (x : α) :
    R*hit K goal t x ≤ a^t*f x := by
  have here (n) (x) (g : goal x) : R≤a^n*f x :=
    (needed x g).trans (le_mul_of_one_le_left (fpos _) (one_le_pow₀ large))
  induction t generalizing x with
  | zero =>
    by_cases g : goal x
    · simpa only [hit,GibbsBarrier.mark,if_pos g,mul_one] using here 0 x g
    · simpa only [hit,GibbsBarrier.mark,if_neg g,mul_zero,pow_zero,one_mul] using fpos x
  | succ t ih =>
    by_cases g : goal x
    · simpa only [hit,if_pos g,mul_one] using here (t+1) x g
    · rw [hit,if_neg g,← average_scale]
      calc
        _ ≤ average K (fun y => a^t*f y) x :=
          Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ih y) (K.nonneg x y))
        _ = a^t*average K f x := average_scale ..
        _ ≤ a^t*(a*f x) := mul_le_mul_of_nonneg_left (step x) (pow_nonneg (by linarith) t)
        _ = _ := by rw [pow_succ,mul_assoc]

def changed (A : Finset V) (start x : V → Bool) := A.filter (fun v => x v ≠ start v)

private theorem update_count (A : Finset V) (s x : V → Bool) (i : V) (b : Bool) :
    (changed A s (Function.update x i b)).card ≤ (changed A s x).card + if i∈A then 1 else 0 := by
  by_cases inside : i∈A
  · rw [if_pos inside]
    apply le_trans _ (Finset.card_insert_le i (changed A s x))
    apply Finset.card_le_card
    intro j mem
    by_cases eq : j=i
    · exact Finset.mem_insert.mpr (.inl eq)
    · obtain ⟨ha,hd⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,by simpa only [Function.update_of_ne eq] using hd⟩)
  · rw [if_neg inside,Nat.add_zero]
    apply Finset.card_le_card
    intro j mem
    obtain ⟨ha,hd⟩ := Finset.mem_filter.mp mem
    have ne : j≠i := fun eq => inside (eq ▸ ha)
    exact Finset.mem_filter.mpr ⟨ha,by simpa only [Function.update_of_ne ne] using hd⟩

def moment (A : Finset V) (start x : V → Bool) : ℝ := 2^(changed A start x).card

def selection [Fintype V] (law : Law V) (A : Finset V) := ∑ i ∈ A, law.p i

private theorem one_bound (coins : GibbsLastUpdate.Coins V) (A : Finset V) (s x : V → Bool) (i : V) :
    GibbsLastUpdate.one coins i (moment A s) x ≤ ((1:ℝ) + if i∈A then 1 else 0) * moment A s x := by
  rw [← GibbsLastUpdate.one_const coins i (((1:ℝ) + if i∈A then 1 else 0)*moment A s x) x]
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_left _ (coins.nonneg i x b)
  have h := pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) (update_count A s x i b)
  by_cases inA : i∈A <;> simpa [moment,inA,pow_succ,mul_comm,show (1:ℝ)+1=2 by norm_num] using h

omit [DecidableEq V] in
private theorem mix_average [Fintype V] (law : Law V) (family : V → Kernel α) (f : α → ℝ) (x : α) :
    average (GibbsSingleSpin.mixture law family) f x = ∑ i, law.p i * average (family i) f x := by
  simp only [average,GibbsSingleSpin.mixture,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem scan_moment [Fintype V] (E : (V → Bool) → ℕ) {z : ℝ} (positive : 0<z)
    (law : Law V) (A : Finset V) (s x : V → Bool) :
    average (GibbsSingleSpin.randomScan E positive law) (moment A s) x ≤ (1+selection law A)*moment A s x := by
  rw [GibbsSingleSpin.randomScan,mix_average]
  calc
    _ ≤ ∑ i, law.p i * (((1:ℝ) + if i∈A then 1 else 0)*moment A s x) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← GibbsHeatCoins.one_eq]
      exact mul_le_mul_of_nonneg_left (one_bound _ _ _ _ _) (law.nonneg i)
    _ = _ := by
      simp only [← mul_assoc,← Finset.sum_mul,mul_add,mul_one,mul_ite,mul_zero,
        Finset.sum_add_distrib,law.total,Finset.sum_ite_mem,Finset.univ_inter,selection]

/-- The only restriction on the energy is that a Gibbs site resamples just one
spin. The site law decides how often the watched set can change. -/
theorem early [Fintype V] (E : (V → Bool) → ℕ) {z : ℝ} (positive : 0<z) (law : Law V)
    (A : Finset V) (start : V → Bool) (goal : (V → Bool) → Prop) [DecidablePred goal] (r t : ℕ)
    (necessary : ∀ x, goal x → r ≤ (changed A start x).card) :
    hit (GibbsSingleSpin.randomScan E positive law) goal t start ≤ (1+selection law A)^t/(2:ℝ)^r := by
  have sel : 0≤selection law A := Finset.sum_nonneg fun i _ => law.nonneg i
  have bound := hit_moment (GibbsSingleSpin.randomScan E positive law) goal (moment A start)
    (2^r) (1+selection law A) (fun _ => by unfold moment; positivity) (by linarith)
    (fun x h => pow_le_pow_right₀ (by norm_num) (necessary x h)) (scan_moment E positive law A start) t start
  have clean : (changed A start start).card=0 := by simp [changed]
  apply (le_div_iff₀ (by positivity)).mpr
  simpa only [moment,clean,pow_zero,mul_one,mul_comm ((2:ℝ)^r)] using bound

private def addr (F : Formula d) (b : Bool) (r : Side (order F)) :=
  IsingImprovementRadius.boundary (IsingImprovementRadius.originalPatch F (IsingImprovementRadius.selectorVertex F b)) r

theorem changes_needed (F : Formula d) (x : State F) (better : Better F x) :
    2*order F+1 ≤ (changed (guard F) (reference F) x).card := by
  let m := SignedCut.flip (reference F) x
  have weight : IsingImprovement.weight F m<0 :=
    (IsingImprovement.cut_improves F m).mpr (by simpa only [m,SignedCut.flip_between] using better)
  obtain ⟨b,many⟩ := IsingImprovementRadius.selector_boundary F m weight
  apply many.trans
  apply Finset.card_le_card_of_injOn (addr F b)
  · intro r hr
    have mem := (Finset.mem_filter.mp hr).2
    have sel : addr F b r ∈ guard F := Finset.mem_image.mpr ⟨(b,r),Finset.mem_univ _,rfl⟩
    apply Finset.mem_filter.mpr ⟨sel,?_⟩
    intro same
    change (reference F (addr F b r) ^^ x (addr F b r))=true at mem
    simp [same] at mem
  · intro a _ b _ eq
    exact congrArg (fun t : IsingPatchLayout.Store _ => t.2.1) (Sum.inl.inj eq)

theorem guard_count (F : Formula d) : (guard F).card ≤ 2*(4*order F+1) := by
  apply Finset.card_image_le.trans
  simp [IsingPatchLayout.Side,IsingPatchNetwork.width,Nat.mul_comm]

omit [DecidableEq V] in
theorem uniform_selection [Fintype V] [Nonempty V] (A : Finset V) :
    selection (uniform V) A = (A.card:ℝ) / Fintype.card V := by
  simp [selection,uniform,div_eq_mul_inv]

theorem verifier_early (F : Formula d) (t : ℕ) {z : ℝ} (positive : 0<z)
    (law : Law (Spin (order F))) :
    hit (GibbsSingleSpin.randomScan (energy F) positive law) (Better F) t (reference F) ≤
      (1+selection law (guard F))^t / (2:ℝ)^(2*order F+1) :=
  early _ positive law (guard F) (reference F) (Better F) _ t (changes_needed F)

private theorem short_observation {n t s k : ℕ} (sites : 0<s) (short : 32*t≤s) (guarded : k≤2*(4*n+1)) :
    (1+(k:ℝ)/s)^t / (2:ℝ)^(2*n+1) ≤ 1/(2:ℝ)^n := by
  have sr : 0<(s:ℝ) := by exact_mod_cast sites
  have tr : 32*(t:ℝ)≤s := by exact_mod_cast short
  have kr : (k:ℝ)≤2*(4*(n:ℝ)+1) := by exact_mod_cast guarded
  let p : ℝ := (k:ℝ)/s
  have scale : (t:ℝ)*p≤((n:ℝ)+1)/2 := by
    dsimp only [p]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ sr).mpr
    have tw := mul_le_mul_of_nonneg_right tr (by positivity : 0≤(k:ℝ))
    have sk := mul_le_mul_of_nonneg_left kr sr.le
    nlinarith only [tw,sk,mul_nonneg (by positivity : 0≤8*(n:ℝ)+14) sr.le]
  have logscale : (t:ℝ)*p ≤ ((n:ℝ)+1)*Real.log 2 := by
    apply scale.trans
    have log : (1/2:ℝ)≤Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_left log (show 0≤(n:ℝ)+1 by positivity)]
  have step : 1+p ≤ Real.exp p := by linarith only [Real.add_one_le_exp p]
  have rate : (1+p)^t ≤ (2:ℝ)^(n+1) := by
    calc
      _ ≤ (Real.exp p)^t := pow_le_pow_left₀ (by dsimp [p]; positivity) step t
      _ = Real.exp ((t:ℝ)*p) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (((n:ℝ)+1)*Real.log 2) := Real.exp_le_exp.mpr logscale
      _ = _ := by rw [← Nat.cast_succ,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have ex : n+1+n=2*n+1 := by omega
  simpa only [one_mul,← pow_add,ex,p] using mul_le_mul_of_nonneg_right rate (by positivity : 0≤(2:ℝ)^n)

instance spinNonempty (F : Formula d) : Nonempty (Spin (order F)) := ⟨addr F false 0⟩

/-- Uniform scan has exponentially small probability of any early improvement,
at every temperature, throughout the first floor(S/32) site updates. -/
theorem uniform_early (F : Formula d) (t : ℕ) {z : ℝ} (positive : 0<z)
    (short : 32*t ≤ Fintype.card (Spin (order F))) :
    hit (GibbsSingleSpin.randomScan (energy F) positive (uniform (Spin (order F)))) (Better F) t (reference F)
      ≤ 1/(2:ℝ)^(order F) := by
  apply (verifier_early F t positive _).trans
  rw [uniform_selection]
  exact short_observation Fintype.card_pos short (guard_count F)

end
end PhysicalPnp.BoundaryScan
