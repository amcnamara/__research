import ExtractPublicSearch

/-! A conditioning control. On two known solutions the answerer is wrong
on every singleton but beats chance on the actual forced law. Its mean
signed correlation exceeds one third, for every allowed width range. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Hostile
variable {I J W : Type} [Fintype J] [DecidableEq J] [DecidableEq W]

open Source

def reply (E : W → Word J) (B : Finset W) (h : Word J) (z : Bit) :=
  z + vote E B h + mark (B.card = 1)

theorem singleton_wrong (E : W → Word J) {B : Finset W} (hc : B.card = 1)
    (h : Word J) (z : Bit) : reply E B h z ≠ z + vote E B h := by
  simp [reply,mark,hc]

def signal (E : W → Word J) (B : Finset W) (h : Word J) : ℝ :=
  𝔼 z, sign (reply E B h z + z)

def rate (E : W → Word J) (B : Finset W) := 𝔼 h, ind (Forced E B h)

def difference (E : W → Word J) (B : Finset W) :=
  3 * score E B (signal E B) - rate E B

theorem at_mask (E : W → Word J) (B : Finset W) (h : Word J) :
    signal E B h * sign (vote E B h) = sign (mark (B.card = 1)) := by
  have he (z : Bit) : reply E B h z + z = mark (B.card=1) + vote E B h := by
    unfold reply
    rw [add_assoc z (vote E B h),add_comm z (_ + _),add_assoc,twice,add_zero,add_comm]
  simp [signal,he,sign_add,mul_assoc]

theorem singleton_loss (E : W → Word J) (x : W) : difference E {x} = -4 := by
  have hf := singleton_forced E {x} (card_singleton _)
  simp [difference,score,rate,hf,at_mask,mark]
  norm_num

theorem empty_loss (E : W → Word J) : difference E ∅ = 0 := by
  simp [difference,score,rate,Forced]

theorem two_rate (E : W → Word J) {x y : W} (h : E x ≠ E y) :
    rate E {x,y} = 1/2 := by
  obtain ⟨j,hj⟩ : ∃ j, E x j ≠ E y j := by
    by_contra! he
    exact h (funext he)
  let F := fun a => ind (Forced E {x,y} a)
  have hd : inner (delta j) (E x + E y) = 1 := by
    rw [inner_delta,Pi.add_apply]
    exact (cases_bit _).resolve_left (mt (agree_iff _ _).mp (Ne.symm hj))
  have eq (a : Word J) : Forced E {x,y} a ↔ inner a (E x + E y) = 0 := by
    rw [forced_iff E (show x ∈ ({x,y} : Finset W) by simp)]
    simp [agrees,inner]
  have total (a : Word J) : F a + F (a + delta j) = 1 := by
    unfold F
    simp only [eq,inner_add,hd]
    rcases cases_bit (inner a (E x + E y)) with he|he <;> simp [he,ind]
  have sum : (𝔼 a, (F a + F (a + delta j))) = 1 := by simp [total]
  rw [expect_add_distrib,avg_shift _ F] at sum
  change (𝔼 a, F a) = _
  linarith

theorem pair_gain (E : W → Word J) {x y : W} (h : E x ≠ E y) :
    difference E {x,y} = 1 := by
  have hn : x ≠ y := mt (congrArg E) h
  have hc : ({x,y} : Finset W).card = 2 := by simp [hn]
  have he : score E {x,y} (signal E {x,y}) = rate E {x,y} := by
    simp [score,at_mask,hc,mark,rate]
  rw [difference,he,two_rate E h]
  norm_num

#print axioms pair_gain

variable [Fintype I] [DecidableEq I] {m n q : ℕ}
variable (E : Word I → Word J) {x y : Word I}

theorem bag_pair (h : E x ≠ E y) (hm : m ≤ n) (r : Rows I (Fin n)) :
    difference E (bag {x,y} hm r) =
      9*(hit hm (eval r x)*hit hm (eval r y)) - 4*hit hm (eval r x) - 4*hit hm (eval r y) := by
  by_cases hx : cut hm (eval r x) = 0 <;> by_cases hy : cut hm (eval r y) = 0 <;>
    simp [bag,filter_insert,filter_singleton,hx,hy,hit,pair_gain E h,singleton_loss,empty_loss]
  norm_num

def gain (m : ℕ) : ℝ := 9*((1/2^m)*(1/2^m)) - 4*(1/2^m) - 4*(1/2^m)

theorem mean_one_width (h : E x ≠ E y) (hm : m ≤ n) :
    (𝔼 r, difference E (bag {x,y} hm r)) = gain m := by
  have hd : x ≠ y := mt (congrArg E) h
  simp_rw [bag_pair E h,expect_sub_distrib,← mul_expect]
  rw [eval_pair x y hd (fun z => hit hm z.1 * hit hm z.2),expect_pair,
    ← Fintype.expect_mul_expect,eval_uniform x (hit hm),eval_uniform y (hit hm),hit_prob]
  rfl

theorem gain_sum (q : ℕ) :
    (∑ i : Fin q, gain i.val) =
      16*(1/2^q) - 12*((1/2^q)*(1/2^q)) - 4 := by
  rw [Fin.sum_univ_eq_sum_range]
  induction q with
  | zero => simp; norm_num
  | succ q ih => rw [sum_range_succ,ih,gain,pow_succ]; ring

theorem sum_lower (q : ℕ) :
    -4 ≤ ∑ i : Fin q, gain i.val := by
  rw [gain_sum]
  have h : 1/(2:ℝ)^q ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_pow₀ (by norm_num)) |>.trans (by simp)
  nlinarith [show 0≤1/(2:ℝ)^q by positivity]

#print axioms mean_one_width
#print axioms sum_lower

theorem header_total (hq : 4 ≤ q) :
    16/(q:ℝ)^2 ≤ 𝔼 p : Fin q × Fin q, gain (width p) := by
  have hpos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [expect_pair,expect_comm,expect_eq_sum_div_card,card_fin,le_div_iff₀ hpos]
  let F (b : ℕ) := if b < 4 then (1:ℝ) else (∑ i : Fin q, gain i.val) / q
  have he (b : Fin q) : (𝔼 a : Fin q, gain (width (a,b))) = F b.val := by
    rw [expect_eq_sum_div_card,card_fin]
    by_cases hb : b.val < 4
    · simp [width,F,hb,sum_const,card_fin,gain]
      field_simp
      ring
    · simp [width,F,hb]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range,show range q = range (4+(q-4)) by rw [Nat.add_sub_of_le hq],
    sum_range_add]
  have h1 : ∑ i ∈ range 4, F i = 4 := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ))
      (fun i hi => if_pos (mem_range.mp hi)),sum_const,card_range]
    norm_num
  have h2 (j : ℕ) : F (4+j) = (∑ i : Fin q, gain i.val) / q := if_neg (by omega)
  simp_rw [h1,h2,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hq,Nat.cast_ofNat]
  have hr : (4:ℝ) ≤ q := by exact_mod_cast hq
  rw [show 16/(q:ℝ)^2*q = 16/q by field_simp; ring]
  field_simp
  rw [div_le_div_iff_of_pos_right hpos]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (sum_lower q))]

theorem pooled (h : E x ≠ E y) (hq : 4 ≤ q) :
    16/(q:ℝ)^2 ≤ 𝔼 s : Seed I q, difference E (bucket {x,y} s) := by
  rw [expect_pair]
  apply (header_total hq).trans_eq
  exact expect_congr rfl fun p _ => (mean_one_width E h (width_le p)).symm

#print axioms pooled

/-- Both points are known, so the answer uses just two public row checks.
On a forced history pick the first survivor rather than evaluating vote. -/
def test (E : Word I → Word J) (x y : Word I) (s : Seed I q) (h : Word J) (z : Bit) :=
  let hx := cut (width_le s.1) (eval s.2 x) = 0
  let hy := cut (width_le s.1) (eval s.2 y) = 0
  z + inner h (E (if hx then x else y)) + (mark hx + mark hy)

theorem on_forced (h : E x ≠ E y) (s : Seed I q) (a : Word J) (z : Bit)
    (hf : Forced E (bucket {x,y} s) a) :
    test E x y s a z = reply E (bucket {x,y} s) a z := by
  have hn : x ≠ y := mt (congrArg E) h
  let B := bucket {x,y} s
  let u := cut (width_le s.1) (eval s.2 x)
  let v := cut (width_le s.1) (eval s.2 y)
  have hw : (if u = 0 then x else y) ∈ B := by
    split
    · next he => exact mem_filter.mpr ⟨by simp,he⟩
    · next he =>
      obtain ⟨w,hw⟩ := hf.1
      rcases mem_filter.mp hw with ⟨hz,hw⟩
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · contradiction
      · exact hw
  have hv := hf.2 _ hw
  have hc : mark (u = 0) + mark (v = 0) = mark (B.card = 1) := by
    dsimp only [B,u,v]
    by_cases hu : cut (width_le s.1) (eval s.2 x) = 0 <;>
      by_cases hw : cut (width_le s.1) (eval s.2 y) = 0 <;>
        simp [mark,bucket,bag,filter_insert,filter_singleton,hu,hw,hn]
  exact congrArg₂ (· + ·) (congrArg (z + ·) hv) hc

theorem pooled_test (h : E x ≠ E y) (hq : 4 ≤ q) :
    mass E (bucket (q := q) {x,y}) < 3 * 𝔼 s : Seed I q,
      score E (bucket {x,y} s) (fun a => 𝔼 z, sign (test E x y s a z + z)) := by
  have he (s : Seed I q) : score E (bucket {x,y} s)
      (fun a => 𝔼 z, sign (test E x y s a z + z)) =
      score E (bucket {x,y} s) (signal E (bucket {x,y} s)) := by
    apply expect_congr rfl
    intro a _
    by_cases hf : Forced E (bucket {x,y} s) a
    · simp only [on_forced E h s a _ hf,signal]
    · simp [hf]
  simp_rw [he]
  have hn : 0 < q := by omega
  have ht := lt_of_lt_of_le (by positivity) (pooled E h hq)
  unfold difference rate at ht
  rw [expect_sub_distrib,← mul_expect] at ht
  exact sub_pos.mp ht

#print axioms pooled_test

/-- Dropping the four special header values reverses the comparison. -/
theorem flat_header (hq : 4 ≤ q) : (∑ i : Fin q, gain i.val) < 0 := by
  rw [gain_sum]
  have h : 1/(2:ℝ)^q ≤ 1/16 := one_div_le_one_div_of_le (by norm_num)
    (show (16:ℝ) ≤ 2^q by exact le_trans (by norm_num : (16:ℝ)≤2^4) (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hq))
  nlinarith [sq_nonneg (1/(2:ℝ)^q)]

def pairSource (n : ℕ) : Form (Fin n) :=
  fun i j k _ b c => i < j ∧ j < k ∧ (b ≠ 0 ∨ c ≠ 0)

theorem pair_ordered : Ordered (pairSource n) := fun _ _ _ _ _ _ h => ⟨h.1,h.2.1⟩

def oneAtFirst (hn : 3 ≤ n) : Bits n := delta ⟨0,by omega⟩

theorem pair_models (hn : 3 ≤ n) :
    solutions (pairSource n) = {0,oneAtFirst hn} := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have hi0 : i.val = 0 := rfl
  have hj1 : j.val = 1 := rfl
  have hk2 : k.val = 2 := rfl
  have hij : i < j := by omega
  have hjk : j < k := by omega
  ext w
  rw [mem_solutions,mem_insert,mem_singleton]
  constructor
  · intro h
    have hzero (r : Fin n) (hr : r ≠ i) : w r = 0 := by
      by_contra hne
      by_cases he : r = j
      · subst r; exact h _ _ _ ⟨hij,hjk,Or.inl hne⟩
      · have hj : j < r := by omega
        exact h _ _ _ ⟨hij,hj,Or.inr hne⟩
    rcases cases_bit (w i) with hi|hi
    · left; ext r
      by_cases hr : r = i
      · subst r; exact hi
      · exact hzero r hr
    · right; ext r
      change w r = delta i r
      by_cases hr : r = i
      · subst r; simp [delta,hi]
      · simp [delta,hr,hzero r hr]
  · rintro (rfl|rfl) a b c ⟨hab,hbc,he⟩
    · simp at he
    · have nb : b ≠ i := by omega
      have nc : c ≠ i := by omega
      change delta i b ≠ 0 ∨ delta i c ≠ 0 at he
      simp [delta,nb,nc] at he

theorem actual_pair (E : Tag) (hn : 3 ≤ n) :
    mass (E.label n) (bucket (q := Schedule.q n) (solutions (pairSource n))) <
    3 * 𝔼 s : History n, score (E.label n) (bucket (solutions (pairSource n)) s)
      (fun a => 𝔼 z, sign (test (E.label n) 0 (oneAtFirst hn) s a z + z)) := by
  rw [pair_models hn]
  apply pooled_test
  · intro he
    have hf := congrFun he (slot ⟨0,by omega⟩)
    simp [E.linear,oneAtFirst,delta] at hf
  · exact le_trans (by omega : 4 ≤ n+2) (Schedule.ceil_le _)

#print axioms flat_header
#print axioms actual_pair

end Hostile
end
end PublicExtraction
