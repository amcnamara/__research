import PhysicalPnp.ThermalShotNoise
import PhysicalPnp.LocalHotTrial

/-! A boundary-spin observation after immobilizing the other internal spins. -/

namespace PhysicalPnp.PinnedChainReadout

open HotChain

/-- There are n+1 internal sites. Site zero is free and its n successors are immobilized. -/
def clamp (n : ℕ) (s : Bool) : Spins (n+1) := Fin.cons s (fun _ => false)

private theorem zero_tail (n : ℕ) (s : Bool) : energy n s false (fun _ => false) = mismatch s false := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [energy]
    have hz := (energy_zero n false false (fun _ => false)).mpr ⟨rfl,fun _ => rfl⟩
    simpa [Fin.tail] using congrArg (mismatch s false + ·) hz

theorem clamped_energy (n : ℕ) (pin s : Bool) :
    energy (n+1) pin false (clamp n s) = mismatch pin s + mismatch s false := by
  simp [clamp,energy,zero_tail]

def zeroSpin {K : Type*} [Field K] (n : ℕ) (pin : Bool) (z : K) : K :=
  z ^ energy (n+1) pin false (clamp n false) /
    (∑ s : Bool, z ^ energy (n+1) pin false (clamp n s))

theorem equal_readout {K : Type*} [Field K] (n : ℕ) (z : K) :
    zeroSpin n false z = 1 / (1+z^2) := by
  simp [zeroSpin,Fintype.sum_bool,clamped_energy,mismatch,add_comm]

theorem opposite_readout {K : Type*} [Field K] [CharZero K] (n : ℕ) {z : K} (pos : z ≠ 0) :
    zeroSpin n true z = 1/2 := by
  simp [zeroSpin,Fintype.sum_bool,clamped_energy,mismatch,← two_mul]
  field_simp
  ring

theorem readout_gap (n : ℕ) {z : ℝ} (pos : 0 < z) :
    zeroSpin n false z - zeroSpin n true z = (1-z^2)/(2*(1+z^2)) := by
  rw [equal_readout,opposite_readout n pos.ne']
  field_simp
  ring

theorem gap_bounds (n : ℕ) {z : ℝ} (pos : 0 < z) (hot : z ≤ 1) :
    (1-z)/2 ≤ zeroSpin n false z - zeroSpin n true z ∧
      zeroSpin n false z - zeroSpin n true z ≤ 1-z := by
  rw [readout_gap n pos]
  have a : 1+z^2 ≤ 1+z := by nlinarith [mul_nonneg pos.le (sub_nonneg.mpr hot)]
  have b : 1+z ≤ 2*(1+z^2) := by nlinarith [sq_nonneg z]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hot)]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hot)]

noncomputable def hotFugacity (q : ℕ) : ℝ := 1 - 1 / q

theorem agrees_with_chain {q : ℕ} (positive : 0<q) :
    hotFugacity q = (HotReadout.fugacity q : ℝ) := by simp [hotFugacity,HotReadout.fugacity_eq positive]

private theorem hotFugacity_mem {q : ℕ} (hq : 2 ≤ q) : 0 < hotFugacity q ∧ hotFugacity q ≤ 1 := by
  have qpos : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  constructor
  · unfold hotFugacity
    have h := (div_lt_one (by linarith : (0:ℝ)<q)).mpr qpos
    linarith
  · unfold hotFugacity
    exact sub_le_self _ (by positivity)

theorem hot_gap_bounds (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    1/(2*(q:ℝ)) ≤ zeroSpin n false (hotFugacity q) - 1/2 ∧
      zeroSpin n false (hotFugacity q) - 1/2 ≤ 1/q := by
  obtain ⟨lo,hi⟩ := hotFugacity_mem hq
  have both := gap_bounds n lo hi
  rw [opposite_readout n lo.ne',hotFugacity,sub_sub_cancel] at both
  simpa only [hotFugacity,div_div,mul_comm (q:ℝ) 2] using both

private theorem prob_mem (n : ℕ) (z : ℝ) : zeroSpin n false z ∈ Set.Icc (0:ℝ) 1 := by
  rw [equal_readout]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg z])⟩

private def mean (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, g => g 0
  | t+1, g => (1-p)*mean p t g + p*mean p t (fun j => g (j+1))

private theorem mean_mono {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (t : ℕ) {f g : ℕ → ℝ}
    (le : ∀ x, f x ≤ g x) : mean p t f ≤ mean p t g := by
  induction t generalizing f g with
  | zero => exact le 0
  | succ t ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih le) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (ih (fun x => le (x+1))) hp.1)

private theorem mean_scale (p c : ℝ) (t : ℕ) (g : ℕ → ℝ) :
    mean p t (fun k => c*g k) = c*mean p t g := by
  induction t generalizing g with
  | zero => rfl
  | succ t ih => simp only [mean,ih]; ring

private theorem mean_complement (p : ℝ) (t : ℕ) (g : ℕ → ℝ) :
    mean p t (fun k => 1-g k) = 1-mean p t g := by
  induction t generalizing g with
  | zero => rfl
  | succ t ih => simp only [mean,ih]; ring

private theorem moment (p : ℝ) (t : ℕ) (a : ℝ) :
    mean p t (fun k => ((k:ℝ)+a)^2) = ((t:ℝ)*p+a)^2 + t*p*(1-p) := by
  induction t generalizing a with
  | zero => simp [mean]
  | succ t ih =>
    have shift : (fun k : ℕ => (((k+1:ℕ):ℝ)+a)^2) = fun k : ℕ => ((k:ℝ)+(a+1))^2 := by
      funext k
      push_cast
      ring
    rw [mean,ih,shift,ih]
    push_cast
    ring

private theorem chebyshev {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (t : ℕ) (event : ℕ → Bool)
    (r : ℝ) (away : ∀ k, event k = true → r^2 ≤ ((k:ℝ)-t*p)^2) :
    r^2 * mean p t (fun k => if event k then 1 else 0) ≤ (t:ℝ)/4 := by
  have point (k : ℕ) : r^2 * (if event k then 1 else 0) ≤ ((k:ℝ) + -(t*p))^2 := by
    cases h : event k
    · simp [sq_nonneg]
    · simpa [h,sub_eq_add_neg] using away k h
  have le := mean_mono hp t point
  rw [mean_scale,moment] at le
  calc
    _ ≤ (t:ℝ) * p * (1-p) := by simpa using le
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (t:ℝ) by positivity) (sq_nonneg (p-1/2))]

/-- A hit means that the free spin was zero. The leaf compares an integer count to an integer threshold. -/
def thresholdAux (K : ℕ) : (t : ℕ) → ℕ → Precision.ShotTest t
  | 0, seen => if K ≤ seen then .leaf ⟨1,by simp⟩ else .leaf ⟨0,by simp⟩
  | t+1, seen => .shot (thresholdAux K t seen) (thresholdAux K t (seen+1))

def threshold (K t : ℕ) := thresholdAux K t 0

/-- Processing a realized record only counts the hits and makes one integer comparison. -/
def decideRecord (K : ℕ) (flags : List Bool) : Bool := decide (K ≤ flags.count true)

def follow : {t : ℕ} → Precision.ShotTest t → Spins t → ℝ
  | _, .leaf yes, _ => yes.val
  | _, .shot miss hit, x => if x 0 then follow hit (Fin.tail x) else follow miss (Fin.tail x)

private theorem threshold_path (K t seen : ℕ) (x : Spins t) :
    follow (thresholdAux K t seen) x = if K ≤ seen + (List.ofFn x).count true then (1:ℝ) else 0 := by
  induction t generalizing seen with
  | zero =>
    by_cases h : K ≤ seen <;> simp [thresholdAux,follow,h]
  | succ t ih =>
    cases h : x 0 <;> simp [thresholdAux,follow,h,ih,List.ofFn_succ,Fin.tail,List.count_cons,Nat.add_assoc,
      Nat.add_comm 1]
    all_goals rfl

theorem record_agrees (K t : ℕ) (x : Spins t) :
    follow (threshold K t) x = if decideRecord K (List.ofFn x) then 1 else 0 := by
  simp [threshold,threshold_path,decideRecord]

private theorem threshold_eq (K t seen : ℕ) (p : ℝ) :
    (thresholdAux K t seen).accept p = mean p t (fun k => if K ≤ seen+k then 1 else 0) := by
  induction t generalizing seen with
  | zero => by_cases h : K ≤ seen <;> simp [thresholdAux,Precision.ShotTest.accept,mean,h]
  | succ t ih => simp [thresholdAux,Precision.ShotTest.accept,mean,ih,Nat.add_assoc,Nat.add_comm 1]

private theorem threshold_lower {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (nonneg : 0 ≤ r)
    (K t : ℕ) (margin : (K:ℝ)+r ≤ t*p) :
    r^2*(1-(threshold K t).accept p) ≤ (t:ℝ)/4 := by
  have bound := chebyshev hp t (fun k => decide (k<K)) r (by
    intro k hk
    have small : (k:ℝ) ≤ K := by exact_mod_cast (of_decide_eq_true hk).le
    have sq := pow_le_pow_left₀ nonneg (show r ≤ t*p-k by linarith) 2
    nlinarith only [sq])
  have complement : (fun k : ℕ => if decide (k<K) then (1:ℝ) else 0) =
      fun k : ℕ => 1-(if K ≤ k then 1 else 0) := by
    funext k
    by_cases h : K ≤ k <;> simp [h,lt_of_not_ge, Nat.not_lt.mpr]
  simpa only [complement,mean_complement,threshold,threshold_eq,Nat.zero_add] using bound

private theorem threshold_upper {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (nonneg : 0 ≤ r)
    (K t : ℕ) (margin : (t:ℝ)*p+r ≤ K) :
    r^2*(threshold K t).accept p ≤ (t:ℝ)/4 := by
  have bound := chebyshev hp t (fun k => decide (K≤k)) r (by
    intro k hk
    have large : (K:ℝ) ≤ k := by exact_mod_cast of_decide_eq_true hk
    exact pow_le_pow_left₀ nonneg (by linarith) 2)
  simpa only [threshold,threshold_eq,Nat.zero_add,decide_eq_true_eq] using bound

def shots (q : ℕ) := 12*q^2
def cutoff (q : ℕ) := 6*q^2+3*q
def reader (q : ℕ) := threshold (cutoff q) (shots q)

private theorem budget_for_bands {q : ℕ} (nonzero : 0 < q) {p r : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (centered : 1/2 + 1/(2*(q:ℝ)) ≤ p) (lower : r ≤ 1/2) :
    2/3 ≤ (reader q).accept p ∧ (reader q).accept r ≤ 1/3 := by
  have qp : (0:ℝ) < q := by exact_mod_cast nonzero
  have ts : (shots q : ℝ) = 12*(q:ℝ)^2 := by simp [shots]
  have ks : (cutoff q : ℝ) = 6*(q:ℝ)^2+3*q := by simp [cutoff]
  have yes := threshold_lower hp (r := 3*(q:ℝ)) (by positivity) (cutoff q) (shots q) (by
    calc
      _ = (shots q:ℝ)*(1/2+1/(2*(q:ℝ))) := by rw [ts,ks]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left centered (by positivity))
  have no := threshold_upper hr (r := 3*(q:ℝ)) (by positivity) (cutoff q) (shots q) (by
    have le := mul_le_mul_of_nonneg_left lower (show 0 ≤ (shots q:ℝ) by positivity)
    rw [ts] at le
    rw [ts,ks]
    linarith)
  have scale : (shots q:ℝ)/4 = (3*(q:ℝ))^2*(1/3) := by rw [ts]; ring
  rw [scale] at yes no
  have positive : 0 < (3*(q:ℝ))^2 := by positivity
  have y := le_of_mul_le_mul_left yes positive
  have z := le_of_mul_le_mul_left no positive
  exact ⟨by change _ ≤ (threshold _ _).accept _; linarith only [y], z⟩

theorem upper_budget (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    2/3 ≤ (reader q).accept (zeroSpin n false (hotFugacity q)) ∧
      (reader q).accept (zeroSpin n true (hotFugacity q)) ≤ 1/3 := by
  rw [opposite_readout n (hotFugacity_mem hq).1.ne']
  exact budget_for_bands (by omega : 0<q) (prob_mem ..) (by constructor <;> norm_num)
    (by linarith only [(hot_gap_bounds n hq).1]) le_rfl

noncomputable def freeZero (n : ℕ) (pin : Bool) (z : ℝ) : ℝ :=
  (∑ x : Spins (n+1), if x 0 = false then z^energy (n+1) pin false x else 0) / partition (n+1) pin false z

theorem free_formula (n : ℕ) (pin : Bool) (z : ℝ) :
    freeZero n pin z = z^mismatch pin false * partition n false false z /
      (z^mismatch pin false * partition n false false z + z^mismatch pin true * partition n true false z) := by
  unfold freeZero
  rw [step, ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
    (fun x => if x 0 = false then z^energy (n+1) pin false x else 0), Fintype.sum_prod_type,Fintype.sum_bool]
  have tail (x : Spins n) : Fin.tail ((Fin.consEquiv (fun _ : Fin (n+1) => Bool)) (false,x)) = x := rfl
  simp [Fin.consEquiv_apply,energy,pow_add,partition,Finset.mul_sum,tail]

private theorem part_pos (n : ℕ) (pin : Bool) {z : ℝ} (pos : 0 < z) : 0 < partition n pin false z :=
  Finset.sum_pos (fun _ _ => pow_pos pos _) Finset.univ_nonempty

private theorem tail_bands (n : ℕ) {z : ℝ} (pos : 0 < z) (hot : z ≤ 1) :
    z * partition n false false z ≤ partition n true false z ∧
      partition n true false z ≤ partition n false false z := by
  have high := gap n z
  have sign := pow_nonneg (sub_nonneg.mpr hot) (n+1)
  refine ⟨?_,by linarith only [high,sign]⟩
  cases n with
  | zero => simp [partition,energy,mismatch]
  | succ n =>
    rw [step,step]
    simp only [mismatch,if_true,Bool.true_eq_false,Bool.false_eq_true,if_false,pow_zero,pow_one,one_mul]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ pos.le hot (n := 2))) (part_pos n true pos).le]

/-- Reading the neighboring spin already reveals a length-independent signal in full-chain equilibrium. -/
theorem free_bands (n : ℕ) {z : ℝ} (pos : 0 < z) (hot : z ≤ 1) :
    1/(1+z) ≤ freeZero n false z ∧ freeZero n true z ≤ 1/2 := by
  obtain ⟨lower,upper⟩ := tail_bands n pos hot
  have a := part_pos n false pos
  have b := part_pos n true pos
  simp only [free_formula,mismatch,if_true,Bool.true_eq_false,Bool.false_eq_true,if_false,pow_zero,pow_one,one_mul]
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left upper pos.le]
  · apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith only [lower]

private theorem free_mem (n : ℕ) (pin : Bool) {z : ℝ} (pos : 0 < z) :
    freeZero n pin z ∈ Set.Icc (0:ℝ) 1 := by
  have a := part_pos n false pos
  have b := part_pos n true pos
  rw [free_formula]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))⟩

theorem free_upper_budget (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    2/3 ≤ (reader (2*q)).accept (freeZero n false (hotFugacity q)) ∧
      (reader (2*q)).accept (freeZero n true (hotFugacity q)) ≤ 1/3 := by
  obtain ⟨pos,hot⟩ := hotFugacity_mem hq
  obtain ⟨yes,no⟩ := free_bands n pos hot
  apply budget_for_bands (by omega : 0<2*q) (free_mem n false pos) (free_mem n true pos) _ no
  have qpos : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  apply le_trans _ yes
  have gap : (1-hotFugacity q)/4 ≤ 1/(1+hotFugacity q)-1/2 := by
    have den : 0 < 1+hotFugacity q := by positivity
    have e : 1/(1+hotFugacity q)-1/2 = (1-hotFugacity q)/(2*(1+hotFugacity q)) := by field_simp; ring
    rw [e,le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hot) (sub_nonneg.mpr hot)]
  have e : (1-hotFugacity q)/4 = 1/(2*(↑(2*q:ℕ):ℝ)) := by
    rw [hotFugacity,sub_sub_cancel]
    push_cast
    field_simp
    ring
  rw [e] at gap
  linarith

theorem lower_budget (n : ℕ) {q t : ℕ} (hq : 2 ≤ q) (test : Precision.ShotTest t)
    (yes : 2/3 ≤ test.accept (zeroSpin n false (hotFugacity q)))
    (no : test.accept (zeroSpin n true (hotFugacity q)) ≤ 1/3) : q^2 ≤ 36*t := by
  rw [opposite_readout n (hotFugacity_mem hq).1.ne'] at no
  let p := zeroSpin n false (hotFugacity q)
  have hp := prob_mem n (hotFugacity q)
  have hr : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have data := (ThermalShotNoise.variance_le_cross hp hr).trans (ThermalShotNoise.classical_bound hp hr test yes no)
  obtain ⟨lo,hi⟩ := hot_gap_bounds n hq
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have nonneg : 0 ≤ p-1/2 := (by positivity : (0:ℝ)≤1/(2*q)).trans lo
  have square := pow_le_pow_left₀ nonneg hi 2
  have scaled := mul_le_mul_of_nonneg_left square (show 0 ≤ 9*(t:ℝ) by positivity)
  have le : (1/4:ℝ) ≤ 9*t*(1/(q:ℝ))^2 := by
    change p*(1-1/2) ≤ _ at data
    linarith only [data,scaled,nonneg]
  rw [div_pow,one_pow,mul_one_div] at le
  have cleared := (le_div_iff₀ (pow_pos qp 2)).mp le
  exact_mod_cast (show (q:ℝ)^2 ≤ 36*(t:ℝ) by linarith)

def sector (n : ℕ) : Finset (Spins (n+1)) := Finset.univ.image (clamp n)

theorem sector_card (n : ℕ) : (sector n).card = 2 := by
  rw [sector,Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa [clamp] using congrFun h 0

theorem sector_iff {n : ℕ} (x : Spins (n+1)) : x ∈ sector n ↔ ∀ i : Fin n, x i.succ = false := by
  constructor
  · intro hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    exact fun i => by simp [clamp]
  · intro clear
    refine Finset.mem_image.mpr ⟨x 0,Finset.mem_univ _,?_⟩
    funext i
    cases i using Fin.cases with
    | zero => simp [clamp]
    | succ i => simp [clamp,clear i]

/-- Audit every immobilized site, stopping on the first unexpected one. -/
def audit {n : ℕ} (x : Spins (n+1)) : Bool × ℕ :=
  let p := LocalHotTrial.probe (fun i : Fin n => x i.succ) (List.finRange n)
  (!p.1,p.2)

theorem audit_correct {n : ℕ} (x : Spins (n+1)) :
    ((audit x).1 = true ↔ x ∈ sector n) ∧ (audit x).2 ≤ n := by
  constructor
  · simp [audit,LocalHotTrial.probe_value,sector_iff,List.any_eq_false]
  · simpa [audit] using LocalHotTrial.probe_bound (fun i : Fin n => x i.succ) (List.finRange n)

/-- Postselecting a uniform entire chain has the opposite resource behavior to direct clamping. -/
theorem uniform_sector (n : ℕ) :
    ((sector n).card : ℚ) / Fintype.card (Spins (n+1)) = 1/(2:ℚ)^n := by
  simp [sector_card,Spins,pow_succ]
  field_simp
  ring

open Std.Sat HotReadout HotSampling

/-- These are the only two nonconstant bond penalties after the intervention. -/
def bonds (pin : Bool) : CNF (Fin 1) := [[(0,pin)],[(0,false)]]

theorem bond_count (n : ℕ) (pin : Bool) (a : Fin 1 → Bool) :
    violations (bonds pin) a = energy (n+1) pin false (clamp n (a 0)) := by
  rw [clamped_energy]
  cases pin <;> cases v : a 0 <;> simp [bonds,violations,CNF.Clause.eval,mismatch,v]

private def bitEquiv : (Fin 1 → Bool) ≃ Bool where
  toFun a := a 0
  invFun s := fun _ => s
  left_inv a := by funext i; exact congrArg a (Subsingleton.elim _ _)
  right_inv _ := rfl

private theorem one_sum {A : Type} [AddCommMonoid A] (g : Bool → A) :
    (∑ a : Fin 1 → Bool, g (a 0)) = g true + g false :=
  (bitEquiv.sum_comp g).trans (Fintype.sum_bool ..)

def seenZero (a : Fin 1 → Bool) : ℚ := if a 0 then 0 else 1

theorem local_zero_law (n : ℕ) (pin : Bool) {b : ℕ} (pos : 0 < b) :
    uniform (fun t => LocalHotTrial.report seenZero (LocalHotTrial.propose (bonds pin) b t)) /
        uniform (fun t => LocalHotTrial.report (fun _ => 1) (LocalHotTrial.propose (bonds pin) b t)) =
      zeroSpin n pin (fugacity (2^b)) := by
  rw [LocalHotTrial.tape_gibbs _ pos, thermal, Gibbs.partition]
  simp_rw [bond_count n pin]
  unfold seenZero
  rw [one_sum (fun s => fugacity (2^b) ^ energy (n+1) pin false (clamp n s) * (if s then 0 else 1)),
    one_sum (fun s => fugacity (2^b) ^ energy (n+1) pin false (clamp n s))]
  simp [zeroSpin,Fintype.sum_bool]

theorem local_accept (pin : Bool) {b : ℕ} (pos : 0 < b) :
    1/2 ≤ uniform (fun t => LocalHotTrial.report (fun _ => 1) (LocalHotTrial.propose (bonds pin) b t)) := by
  rw [LocalHotTrial.tape_weight,LocalHotTrial.global_acceptance,rate,uniform]
  simp_rw [bond_count 0 pin]
  rw [one_sum (fun s => fugacity (2^b) ^ energy 1 pin false (clamp 0 s))]
  have two : 1 < 2^b := one_lt_pow₀ (by decide) pos.ne'
  have den : (2:ℚ) ≤ (2^b:ℕ) := by exact_mod_cast two
  have zhalf : (1/2:ℚ) ≤ fugacity (2^b) := by
    rw [fugacity_eq (pow_pos (by decide) _)]
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2) den
    linarith
  cases pin <;> simp [clamped_energy,mismatch] <;> nlinarith [sq_nonneg (fugacity (2^b))]

theorem local_work (pin : Bool) (b : ℕ) (a : Fin 1 → Bool) (u : LocalHotTrial.Blocks (bonds pin).length b) :
    1 + (bonds pin).length + (LocalHotTrial.trial (bonds pin) a u).literalReads +
      (LocalHotTrial.trial (bonds pin) a u).digitReads ≤ 5 + 2*b := by
  simpa [bonds,Padding.literalCount,Nat.mul_comm] using LocalHotTrial.proposal_cost (bonds pin) a u

/-- A fixed-budget alternative retains rejections. Its flag is zero exactly for an accepted zero spin. -/
def directFlag (pin : Bool) (b : ℕ) (t : LocalHotTrial.Bits (1+(bonds pin).length*b)) : Bool :=
  match LocalHotTrial.propose (bonds pin) b t with
  | none => true
  | some a => a 0

def directRate (pin : Bool) (b : ℕ) : ℚ := uniform (fun t => if directFlag pin b t then 1 else 0)

private theorem away_zero {A : Type} [Fintype A] [Nonempty A] (g : A → ℚ) :
    uniform (fun a => 1-g a) = 1-uniform g := by
  have nz : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [uniform,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,sub_div]
  rw [div_self nz]

theorem direct_rates (pin : Bool) (b : ℕ) :
    directRate pin b = if pin then 1/2 + 1/(2*(2:ℚ)^b) else 1/2 := by
  have event (t) : (if directFlag pin b t then (1:ℚ) else 0) =
      1-LocalHotTrial.report seenZero (LocalHotTrial.propose (bonds pin) b t) := by
    cases out : LocalHotTrial.propose (bonds pin) b t with
    | none => simp [directFlag,out,LocalHotTrial.report]
    | some a => cases h : a 0 <;> simp [directFlag,out,LocalHotTrial.report,seenZero,h]
  have gated (a : Fin 1 → Bool) :
      uniform (fun u : LocalHotTrial.Blocks (bonds pin).length b =>
        if (LocalHotTrial.trial (bonds pin) a u).accept then seenZero a else 0) =
      if a 0 then 0 else LocalHotTrial.acceptance (b := b) (bonds pin) a := by
    cases h : a 0 <;> simp [seenZero,h,LocalHotTrial.acceptance,uniform_const]
  rw [directRate]
  simp_rw [event]
  rw [away_zero,LocalHotTrial.tape_weight,LocalHotTrial.weight]
  simp_rw [gated,LocalHotTrial.acceptance_exact,bond_count 0 pin,clamped_energy]
  rw [uniform,one_sum (fun s => if s then (0:ℚ) else (1-1/(2:ℚ)^b)^(mismatch pin s+mismatch s false))]
  cases pin <;> simp [mismatch] <;> ring

/-- With q=2^b, a fixed 12q² independent, bounded-work proposals suffice, including rejections. -/
theorem direct_budget (b : ℕ) :
    2/3 ≤ (reader (2^b)).accept (directRate true b : ℝ) ∧
      (reader (2^b)).accept (directRate false b : ℝ) ≤ 1/3 := by
  rw [direct_rates,direct_rates]
  simp only [if_true,Bool.false_eq_true,if_false,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_pow]
  have one : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    (show 2 ≤ 2*(2:ℝ)^b by linarith)
  apply budget_for_bands (pow_pos (by decide) b)
  · constructor <;> dsimp <;> linarith [show (0:ℝ) ≤ 1/(2*(2:ℝ)^b) by positivity]
  · constructor <;> norm_num
  · simp
  · rfl

theorem direct_total_work (pin : Bool) (b : ℕ)
    (a : Fin (shots (2^b)) → (Fin 1 → Bool))
    (u : Fin (shots (2^b)) → LocalHotTrial.Blocks (bonds pin).length b) :
    (∑ i, (1 + (bonds pin).length + (LocalHotTrial.trial (bonds pin) (a i) (u i)).literalReads +
      (LocalHotTrial.trial (bonds pin) (a i) (u i)).digitReads)) ≤ 12*(2^b)^2*(5+2*b) := by
  simpa [shots] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => local_work pin b (a i) (u i))

example : zeroSpin 5 false (1/2:ℚ) = 4/5 ∧ zeroSpin 5 true (1/2:ℚ) = 1/2 := by
  rw [equal_readout,opposite_readout _ (by norm_num)]
  norm_num

example : directRate false 1 = 1/2 ∧ directRate true 1 = 3/4 := by
  rw [direct_rates,direct_rates]
  norm_num

end PhysicalPnp.PinnedChainReadout
