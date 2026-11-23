import PhysicalPnp.FixedBathWire
import PhysicalPnp.FixedBathSampler
import Mathlib.Data.Nat.Log

/-! Exact uniform tickets for the fixed-bath sampler using independent fair bits. -/
namespace PhysicalPnp.FixedBathTickets

open scoped BigOperators

def bits (M : ℕ) := Nat.clog 2 M
abbrev Block (M : ℕ) := Fin (bits M) → Bool

theorem fits (M : ℕ) : M ≤ 2^bits M := Nat.le_pow_clog (by decide) _

/-- Reject precisely the binary words outside the desired interval. -/
def draw (M : ℕ) (u : Block M) : Option (Fin M) :=
  let j := HotSampling.bitIndex (bits M) u
  if h : j.val<M then some ⟨j.val,h⟩ else none

def word {M : ℕ} (j : Fin M) : Block M :=
  (HotSampling.bitIndex (bits M)).symm (j.castLE (fits M))

theorem draw_word {M : ℕ} (t : Fin M) : draw M (word t) = some t := by
  simp [draw,word,t.isLt]

theorem draw_some_iff {M : ℕ} (u : Block M) (t : Fin M) : draw M u=some t ↔ u=word t := by
  constructor
  · intro h
    simp only [draw] at h
    split at h
    · apply (HotSampling.bitIndex (bits M)).injective
      rw [word,Equiv.apply_symm_apply]
      exact Fin.ext (congrArg (fun j : Fin M => j.val) (Option.some.inj h))
    · contradiction
  · rintro rfl
    exact draw_word t

private theorem score_sum (M : ℕ) (g : Fin M → ℚ) :
    (∑ u : Block M, (draw M u).elim 0 g) = ∑ t, g t := by
  have expand (u : Block M) : (draw M u).elim 0 g = ∑ t, if draw M u=some t then g t else 0 := by
    cases h : draw M u <;> simp
  simp_rw [expand,draw_some_iff]
  rw [Finset.sum_comm]
  simp

def rate (M : ℕ) : ℚ := M / (2:ℚ)^bits M

theorem rate_pos {M : ℕ} (hm : 0<M) : 0<rate M :=
  div_pos (by exact_mod_cast hm) (by positivity)

theorem rate_band {M : ℕ} (hm : 0<M) : 1/2 ≤ rate M ∧ rate M ≤ 1 := by
  have pool : 2^bits M ≤ 2*M := by
    by_cases one : M=1
    · subst M; simp [bits]
    have large : 1<M := by omega
    have pos : 0<bits M := Nat.clog_pos (by decide) large
    have last : 2^(bits M).pred<M := Nat.pow_pred_clog_lt_self (by decide) large
    rw [← Nat.succ_pred_eq_of_pos pos,pow_succ]
    omega
  unfold rate
  constructor
  · apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    simpa only [one_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_comm] using
      (show ((2^bits M:ℕ):ℚ) ≤ (↑(2*M:ℕ):ℚ) by exact_mod_cast pool)
  · apply (div_le_iff₀ (by positivity)).mpr
    simpa only [one_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (show (M:ℚ) ≤ (↑(2^bits M:ℕ):ℚ) by exact_mod_cast fits M)

/-- One accepted fair block leaves the uniform law on the ticket values. -/
theorem trial {M : ℕ} (hm : 0<M) (g : Fin M → ℚ) (v : ℚ) :
    HotSampling.uniform (fun u => (draw M u).elim v g) =
      rate M * HotSampling.uniform g + (1-rate M)*v := by
  have shift (o : Option (Fin M)) : o.elim v g = o.elim 0 (fun t => g t-v)+v := by
    cases o <;> simp
  have den : (M:ℚ)≠0 := by exact_mod_cast hm.ne'
  simp only [HotSampling.uniform,shift,Finset.sum_add_distrib,score_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Block,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,rate]
  field_simp [den]
  ring

theorem accepted_law {M : ℕ} (hm : 0<M) (g : Fin M → ℚ) :
    HotSampling.uniform (fun u => (draw M u).elim 0 g) / rate M = HotSampling.uniform g := by
  rw [trial hm]
  simp [(rate_pos hm).ne']

theorem success {M : ℕ} (hm : 0<M) :
    HotSampling.uniform (fun u => (draw M u).elim (0:ℚ) (fun _ => 1)) = rate M := by
  letI : NeZero M := ⟨hm.ne'⟩
  rw [trial hm,HotSampling.uniform_const]
  ring

/-- Stop after the first accepted word, or after the finite supply of r blocks. -/
def run (M : ℕ) : (r : ℕ) → (Fin r → Block M) → Option (Fin M)
  | 0, _ => none
  | r+1, u => match draw M (u 0) with
    | some j => some j
    | none => run M r (Fin.tail u)

private theorem uniform_head {S : Type*} [Fintype S] (r : ℕ) (f : (Fin (r+1) → S) → ℚ) :
    HotSampling.uniform f = HotSampling.uniform (fun t : S =>
      HotSampling.uniform (fun u : Fin r → S => f (Fin.cons t u))) := by
  simp only [HotSampling.uniform,← Finset.sum_div,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,pow_succ,div_div]
  rw [← (Fin.consEquiv (fun _ : Fin (r+1) => S)).sum_comp f,Fintype.sum_prod_type]
  simp only [Nat.cast_mul,Nat.cast_pow]
  rfl

theorem first_law {M : ℕ} (hm : 0<M) (g : Fin M → ℚ) (fallback : ℚ) (r : ℕ) :
    HotSampling.uniform (fun u => (run M r u).elim fallback g) =
      (1-(1-rate M)^r)*HotSampling.uniform g + (1-rate M)^r*fallback := by
  induction r with
  | zero => simp [run,HotSampling.uniform_const]
  | succ r ih =>
    let previous := (1-(1-rate M)^r)*HotSampling.uniform g + (1-rate M)^r*fallback
    have head (t : Block M) :
        HotSampling.uniform (fun u : Fin r → Block M => (run M (r+1) (Fin.cons t u)).elim fallback g) =
          (draw M t).elim previous g := by
      cases h : draw M t with
      | none => simpa only [run,Fin.cons_zero,Fin.tail_cons,h,Option.elim_none,previous] using ih
      | some val => simp [run,h,HotSampling.uniform_const]
    rw [uniform_head]
    simp only [head,trial hm,previous,pow_succ]
    ring

theorem failure_eq {M : ℕ} (hm : 0<M) (r : ℕ) :
    HotSampling.uniform (fun u => (run M r u).elim (1:ℚ) (fun _ => 0)) = (1-rate M)^r := by
  letI : NeZero M := ⟨hm.ne'⟩
  rw [first_law hm,HotSampling.uniform_const]
  ring

theorem failure_bound {M : ℕ} (hm : 0<M) (r : ℕ) :
    HotSampling.uniform (fun u => (run M r u).elim (1:ℚ) (fun _ => 0)) ≤ (1/2:ℚ)^r := by
  rw [failure_eq hm]
  have ⟨lo,hi⟩ := rate_band hm
  exact pow_le_pow_left₀ (sub_nonneg.mpr hi) (by linarith only [lo]) r

theorem almost_sure {M : ℕ} (hm : 0<M) : Filter.Tendsto
    (fun r => (HotSampling.uniform (fun u => (run M r u).elim (1:ℚ) (fun _ => 0)):ℝ)) Filter.atTop (nhds 0) := by
  simp only [failure_eq hm,Rat.cast_pow,Rat.cast_sub,Rat.cast_one]
  have pos : (0:ℝ)<rate M := by exact_mod_cast rate_pos hm
  have hi : (rate M:ℝ)≤1 := by exact_mod_cast (rate_band hm).2
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hi) (by linarith only [pos])

/-- Actual number of blocks touched by the bounded algorithm. -/
def blocksUsed (M : ℕ) : (r : ℕ) → (Fin r → Block M) → ℕ
  | 0, _ => 0
  | r+1, u => match draw M (u 0) with
    | some _ => 1
    | none => 1+blocksUsed M r (Fin.tail u)

private theorem uniform_add_one {S : Type*} [Fintype S] [Nonempty S] (f : S → ℚ) :
    HotSampling.uniform (fun u => 1+f u) = 1+HotSampling.uniform f := by
  calc
    _ = HotSampling.uniform (fun _ : S => 1) + HotSampling.uniform f := by
      simp only [HotSampling.uniform,Finset.sum_add_distrib,add_div]
    _ = _ := by rw [HotSampling.uniform_const]

theorem used_mean {M : ℕ} (hm : 0<M) (r : ℕ) :
    HotSampling.uniform (fun u => (blocksUsed M r u : ℚ)) = HotSampling.attempts (rate M) r := by
  letI : NeZero M := ⟨hm.ne'⟩
  induction r with
  | zero => simp [blocksUsed,HotSampling.attempts,HotSampling.uniform_const]
  | succ r ih =>
    let rest := 1+HotSampling.attempts (rate M) r
    have h (t : Block M) :
        HotSampling.uniform (fun u : Fin r → Block M => (blocksUsed M (r+1) (Fin.cons t u):ℚ)) =
          (draw M t).elim rest (fun _ => 1) := by
      cases selected : draw M t with
      | none => simpa [blocksUsed,selected,rest,uniform_add_one] using congrArg (fun z : ℚ => 1+z) ih
      | some j => simp [blocksUsed,selected,HotSampling.uniform_const]
    rw [uniform_head]
    simp only [h,trial hm,HotSampling.uniform_const,HotSampling.attempts,rest]
    ring

theorem capped_attempts {M : ℕ} (hm : 0<M) (r : ℕ) : HotSampling.attempts (rate M) r ≤ 1/rate M := by
  have p := rate_pos hm
  have miss := sub_nonneg.mpr (rate_band hm).2
  induction r with
  | zero => simpa [HotSampling.attempts] using (one_div_nonneg.mpr p.le)
  | succ r ih =>
    rw [HotSampling.attempts]
    calc
      _ ≤ 1+(1-rate M)*(1/rate M) := add_le_add_left (mul_le_mul_of_nonneg_left ih miss) _
      _ = _ := by field_simp [p.ne']

theorem attempts_le_two {M : ℕ} (hm : 0<M) (r : ℕ) : HotSampling.attempts (rate M) r ≤ 2 := by
  apply (capped_attempts hm r).trans
  apply (div_le_iff₀ (rate_pos hm)).mpr
  linarith only [(rate_band hm).1]

/-- Mean fair bits for the capped procedure, including zero-bit singleton tickets. -/
def bitCost (M r : ℕ) :=
  HotSampling.uniform (fun u : Fin r → Block M => (bits M : ℚ) * blocksUsed M r u)

theorem bit_cost_eq {M : ℕ} (hm : 0<M) (r : ℕ) : bitCost M r = bits M * HotSampling.attempts (rate M) r := by
  rw [← used_mean hm]
  simp only [bitCost,HotSampling.uniform,← Finset.mul_sum]
  ring

def meanBits (M : ℕ) : ℚ := (bits M:ℚ)/rate M

theorem bit_cost_le_mean {M : ℕ} (hm : 0<M) (r : ℕ) : bitCost M r ≤ meanBits M := by
  rw [bit_cost_eq hm,meanBits,div_eq_mul_inv,← one_div]
  exact mul_le_mul_of_nonneg_left (capped_attempts hm r) (Nat.cast_nonneg' _)

theorem mean_bits_le_two {M : ℕ} (hm : 0<M) : meanBits M ≤ 2*bits M := by
  have h : 1/rate M ≤ 2 := (div_le_iff₀ (rate_pos hm)).mpr (by linarith only [(rate_band hm).1])
  rw [meanBits,div_eq_mul_inv,← one_div,mul_comm (2:ℚ)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg' _)

/-- Summing the survival probability for every extra block gives the mean bit
count with unlimited retries. -/
theorem expected_bits {M : ℕ} (hm : 0<M) :
    (∑' r : ℕ, (bits M:ℝ)*(1-(rate M:ℝ))^r) = (meanBits M:ℝ) := by
  have pos : (0:ℝ)<rate M := by exact_mod_cast rate_pos hm
  have hi : (rate M:ℝ)≤1 := by exact_mod_cast (rate_band hm).2
  simp only [meanBits,Rat.cast_div,Rat.cast_natCast]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (sub_nonneg.mpr hi) (by linarith only [pos]),sub_sub_cancel,div_eq_mul_inv]

theorem singleton : bits 1=0 ∧ rate 1=1 ∧ ∀ u : Block 1, draw 1 u=some 0 := by
  refine ⟨by simp [bits],by simp [rate,bits],?_⟩
  intro u
  apply (draw_some_iff ..).mpr
  funext i
  have h := i.isLt
  simp [bits] at h

/-- Minimal fixed block length for the M=q^C possible visible-state tickets. -/
theorem macro_bits_le (n C : ℕ) : bits ((FixedBathWire.radix n)^C) ≤ 2*(n+1)*C := by
  apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
  exact (Nat.pow_le_pow_left (FixedBathWire.radix_upper n) C).trans_eq (pow_mul ..).symm

theorem macro_mean_bits (n C : ℕ) : meanBits ((FixedBathWire.radix n)^C) ≤ 4*(n+1)*C := by
  have pos := pow_pos (Nat.zero_lt_of_lt (FixedBathWire.radix_gt n)) C
  have width : (bits ((FixedBathWire.radix n)^C):ℚ) ≤ 2*(n+1:ℚ)*C := by exact_mod_cast macro_bits_le n C
  exact (mean_bits_le_two pos).trans (by linarith only [width])

theorem macro_bit_cost (n C r : ℕ) : bitCost ((FixedBathWire.radix n)^C) r ≤ 4*(n+1)*C :=
  (bit_cost_le_mean (pow_pos (Nat.zero_lt_of_lt (FixedBathWire.radix_gt n)) C) r).trans (macro_mean_bits n C)

theorem ternary : bits 3=2 ∧ rate 3=3/4 := by
  have width : bits 3=2 := by
    apply Nat.le_antisymm ((Nat.le_pow_iff_clog_le (by decide : 1<2)).mp (by decide : 3≤2^2))
    exact (Nat.pow_lt_iff_lt_clog (by decide : 1<2)).mp (by decide : 2^1<3)
  exact ⟨width,by norm_num [rate,width]⟩

theorem ternary_mean_bits : meanBits 3=8/3 := by norm_num [meanBits,ternary.1,ternary.2]

/-- The n+1 independent ternary draws in one path proposal, with each step
retried separately, cost exactly 8(n+1)/3 fair bits in expectation. -/
theorem path_mean_bits (n : ℕ) : (∑ _ : Fin (n+1), meanBits 3) = (8/3:ℚ)*(n+1) := by
  simp [ternary_mean_bits,mul_comm]

theorem path_bits_le (n r : ℕ) : (∑ _ : Fin (n+1), bitCost 3 r) ≤ (8/3:ℚ)*(n+1) :=
  (Finset.sum_le_sum (fun (_ : Fin (n+1)) _ => bit_cost_le_mean (by decide : 0<3) r)).trans_eq (path_mean_bits n)

def ticketMass {M : ℕ} (t : Fin M) :=
  HotSampling.uniform (fun u => (draw M u).elim 0 (fun j => if t=j then (1:ℚ) else 0)) / rate M

theorem ticket_mass {M : ℕ} (hm : 0<M) (t : Fin M) : ticketMass t=1/M := by
  rw [ticketMass,accepted_law hm]
  simp [HotSampling.uniform]

theorem ternary_path_law (n : ℕ) (g : (Fin (n+1) → Fin 3) → ℚ) :
    (∑ t, (∏ i, ticketMass (t i))*g t) = HotSampling.uniform g := by
  simp only [ticket_mass (by decide : 0<3),Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    HotSampling.uniform,Fintype.card_fun,Nat.cast_pow,Nat.cast_ofNat,← Finset.mul_sum,div_pow,one_pow]
  ring

/-- Independent accepted fair-bit trits drive the same conditional Gibbs path law
as the original sampler with a supplied uniform ternary tape. -/
theorem walk_law (n : ℕ) (left right : Bool) (g : HotChain.Spins n → ℚ) :
    (∑ t : Fin (n+1) → Fin 3, (∏ i, ticketMass (t i))*FixedBathSampler.score g (FixedBathSampler.draw n left right t))
      / FixedBathSampler.accept n left right =
    (∑ x, (1/2:ℚ)^HotChain.energy n left right x * g x) / Gibbs.partition (HotChain.energy n left right) (1/2) := by
  rw [ternary_path_law,FixedBathSampler.accepted_law]

end PhysicalPnp.FixedBathTickets
