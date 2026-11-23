import PhysicalPnp.WarmPartitionEstimate
import PhysicalPnp.WarmCoinSamplerTickets
import PhysicalPnp.PinnedChainReadout

/-! Independent repetitions of each finitely prepared pinned-spin experiment.
The returned partition estimate consumes only integer counts and public
data. Its finite-tape failure probability is at most one third. -/

namespace PhysicalPnp.WarmPartitionTrials

open WarmPartitionEstimate
open ThermalPinning (Bits)
open private mean chebyshev from PhysicalPnp.PinnedChainReadout

noncomputable abbrev avg {A : Type*} [Fintype A] := @WarmCoinSampler.mean A _

def count {A : Type*} (flag : A → Bool) : (t : ℕ) → (Fin t → A) → ℕ
  | 0, _ => 0
  | t+1, tape => (if flag (tape 0) then 1 else 0) + count flag t (Fin.tail tape)

def frequency {A : Type*} (flag : A → Bool) (t : ℕ) (tape : Fin t → A) : ℚ :=
  (count flag t tape : ℚ) / t

private theorem mean_branch {A : Type*} [Fintype A] [Nonempty A] (flag : A → Bool) (x y : ℝ) :
    avg (fun a => if flag a then y else x) =
      (1 - avg (fun a => if flag a then (1:ℝ) else 0))*x + avg (fun a => if flag a then (1:ℝ) else 0)*y := by
  have eq (a : A) : (if flag a then y else x) = x + (if flag a then (1:ℝ) else 0)*(y-x) := by
    cases flag a <;> simp
  simp only [eq, avg, WarmCoinSampler.mean_add, WarmCoinSampler.mean_const]
  simp only [WarmCoinSampler.mean, ← Finset.sum_mul]
  ring

private theorem count_law {A : Type*} [Fintype A] [Nonempty A] (flag : A → Bool) (t : ℕ) (g : ℕ → ℝ) :
    avg (fun tape => g (count flag t tape)) =
      mean (avg (fun a => if flag a then (1:ℝ) else 0)) t g := by
  induction t generalizing g with
  | zero => simp [count, mean, avg, WarmCoinSampler.mean_const]
  | succ t ih =>
    unfold avg
    rw [WarmCoinSampler.mean_head]
    have head (a : A) : avg (fun tail => g (count flag (t+1) (Fin.cons a tail))) =
        if flag a then mean (avg (fun v => if flag v then (1:ℝ) else 0)) t (fun k => g (k+1))
        else mean (avg (fun v => if flag v then (1:ℝ) else 0)) t g := by
      cases h : flag a <;> simp only [count, Fin.cons_zero, Fin.tail_cons, h, Bool.false_eq_true,
        if_false, if_true, zero_add, Nat.one_add, reduceCtorEq]
      · exact ih g
      · exact ih (fun j => g (j+1))
    change avg (fun a => avg (fun tail => g (count flag (t+1) (Fin.cons a tail)))) = _
    simp_rw [head]
    rw [mean_branch]
    rfl

/-- Independent draws within a row, with the deterministic preparation bias
already charged to half the row's additive error allowance. -/
theorem row_failure {A : Type*} [Fintype A] [Nonempty A] (flag : A → Bool) (target : ℚ)
    (t B : ℕ) (ht : 0 < t) (hB : 0 < B)
    (calibration : |avg (fun a => if flag a then (1:ℝ) else 0) - (target:ℝ)| ≤ 1/(2*(B:ℝ))) :
    avg (fun tape => if 1/(B:ℚ) < |frequency flag t tape - target| then (1:ℝ) else 0) ≤ (B:ℝ)^2/t := by
  let p := avg (fun a => if flag a then (1:ℝ) else 0)
  let event := fun n : ℕ => decide (1/(B:ℚ) < |(n:ℚ)/t - target|)
  have pb : p ∈ Set.Icc (0:ℝ) 1 := WarmCoinSampler.mean_band (fun a => by cases flag a <;> norm_num)
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  have away (n : ℕ) (bad : event n = true) : ((t:ℝ)/(2*B))^2 ≤ ((n:ℝ)-t*p)^2 := by
    have rq := of_decide_eq_true bad
    have far : (1:ℝ)/B < |(n:ℝ)/t - target| := by
      have cast := (Rat.cast_lt (K := ℝ)).mpr rq
      push_cast at cast
      exact cast
    have tri := abs_sub_le ((n:ℝ)/t) p (target:ℝ)
    change |p-(target:ℝ)| ≤ _ at calibration
    have half : 1/(2*(B:ℝ)) ≤ |(n:ℝ)/t-p| := by
      have twice : 1/(B:ℝ) = 1/(2*B)+1/(2*B) := by field_simp; ring
      linarith only [far, tri, calibration, twice]
    have mul := mul_le_mul_of_nonneg_left half tp.le
    have eq : (t:ℝ) * |(n:ℝ)/t-p| = |(n:ℝ)-t*p| := by
      rw [← abs_of_pos tp, ← abs_mul, abs_of_pos tp, mul_sub, mul_div_cancel₀ _ tp.ne']
    rw [eq] at mul
    have low : (t:ℝ)/(2*B) ≤ |(n:ℝ)-t*p| := by simpa only [mul_one_div] using mul
    exact (pow_le_pow_left₀ (by positivity) low 2).trans_eq (sq_abs _)
  have cheb := chebyshev pb t event ((t:ℝ)/(2*B)) away
  let g := fun n => if event n then (1:ℝ) else 0
  change ((t:ℝ)/(2*B))^2 * mean p t g ≤ t/4 at cheb
  have expr (tape : Fin t → A) : (if 1/(B:ℚ) < |frequency flag t tape-target| then (1:ℝ) else 0) = g (count flag t tape) := by simp [g,event,frequency]
  simp_rw [expr]
  rw [count_law]
  change mean p t g ≤ (B:ℝ)^2/t
  apply (le_div_iff₀ tp).mpr
  have scale := mul_le_mul_of_nonneg_right cheb (show 0 ≤ 4*(B:ℝ)^2/t by positivity)
  have lhs : ((t:ℝ)/(2*B))^2 * mean p t g * (4*B^2/t) = mean p t g*t := by field_simp; ring
  have rhs : ((t:ℝ)/4)*(4*B^2/t) = (B:ℝ)^2 := by field_simp; ring
  rwa [lhs,rhs] at scale

def shots (d k : ℕ) := 3 * (d+1) * (resolution d k)^2

def report (E : Bits d → ℕ) {A : Fin d → Type*} (flag : ∀ i, A i → Bool) (k : ℕ)
    (tape : (i : Fin d) → Fin (shots d k) → A i) : ℚ :=
  estimate E (fun i => frequency (flag i) (shots d k) (tape i))

private theorem projection {I : Type*} [Fintype I] [DecidableEq I] (A : I → Type*)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (i : I) (f : A i → ℝ) :
    avg (fun x : (j : I) → A j => f (x i)) = avg f := by
  classical
  let e := Equiv.piSplitAt i A
  let observe := fun pair : A i × ((j : {j : I // j ≠ i}) → A j) => f pair.1
  have prod := WarmCoinSampler.mean_equiv e observe
  change avg (fun x : (j : I) → A j => f (x i)) = avg observe at prod
  rw [prod]
  simp only [observe, avg, WarmCoinSampler.mean, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  have pos : (Fintype.card ((j : {j : I // j ≠ i}) → A j) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

/-- Every run returns an explicit rational. At least two thirds of the
uniform batch of independently prepared rows produce the advertised factor. -/
theorem failure (E : Bits d → ℕ) (bounded : BoundedFlips E) (k : ℕ) {A : Fin d → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (flag : ∀ i, A i → Bool)
    (calibration : ∀ i, |avg (fun a => if flag i a then (1:ℝ) else 0) - (probabilities d E i : ℝ)|
      ≤ 1/(2*(resolution d k : ℝ))) :
    let Z := Gibbs.partition E z
    let f := 1 + 1/((k:ℚ)+1)
    avg (fun tape => if Z ≤ f*report E flag k tape ∧ report E flag k tape ≤ f*Z then (0:ℝ) else 1) ≤ 1/3 := by
  let B := resolution d k
  let t := shots d k
  let f : ℚ := 1+1/((k:ℚ)+1)
  let Z := Gibbs.partition E z
  let bad (i : Fin d) (row : Fin t → A i) : ℝ :=
    if 1/(B:ℚ) < |frequency (flag i) t row-probabilities d E i| then 1 else 0
  have bp := resolution_pos d k
  have tp : 0 < t := by dsimp [t, shots]; positivity
  have pos (i : Fin d) (row : Fin t → A i) : 0 ≤ bad i row := by dsimp [bad]; split <;> norm_num
  have point (tape : (i : Fin d) → Fin t → A i) :
      (if Z ≤ f*report E flag k tape ∧ report E flag k tape ≤ f*Z then (0:ℝ) else 1) ≤
        ∑ i, bad i (tape i) := by
    split
    · exact Finset.sum_nonneg (fun i _ => pos i _)
    · rename_i miss
      by_contra! small
      apply miss
      apply stable E bounded k
      intro i
      by_contra! far
      have val : bad i (tape i) = 1 := if_pos far
      have one := Finset.single_le_sum (s := Finset.univ) (f := fun j => bad j (tape j))
        (fun j _ => pos j _) (Finset.mem_univ i)
      linarith only [small,val,one]
  have row (i : Fin d) : avg (bad i) ≤ (B:ℝ)^2/t := row_failure _ _ t B tp bp (calibration i)
  have joined : avg (fun tape : (i : Fin d) → Fin t → A i => ∑ i, bad i (tape i)) =
      ∑ i, avg (bad i) := by
    calc
      _ = ∑ i, avg (fun tape : (i : Fin d) → Fin t → A i => bad i (tape i)) := by
        simp only [avg, WarmCoinSampler.mean, ← Finset.sum_div]
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_congr rfl fun i _ => projection _ i _
  have joined_le := (WarmCoinSampler.mean_le point).trans (joined.le.trans (Finset.sum_le_sum fun i _ => row i))
  apply joined_le.trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have bpr : (0:ℝ) < B := by exact_mod_cast bp
  change (d:ℝ)*((B:ℝ)^2/(3*(d+1)*B^2 : ℕ)) ≤ 1/3
  push_cast
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (B:ℝ)]

end PhysicalPnp.WarmPartitionTrials
