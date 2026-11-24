import PhysicalPnp.FixedSearchDotDialogueFourier
import PhysicalPnp.FixedSearchCrossingProtocol

/-! Integer discrepancy bounds for interactive communication with the two
inputs held on opposite sides. A transcript partition may contain empty
rectangles. The receiving party may compute any Boolean function of the
complete transcript and its entire local word. -/
namespace PhysicalPnp.FixedSearch.DotDialogue

open CubicEncoding (sign)
open Crossing.Preparation (Dialog transcript)
open scoped BigOperators

variable {n h : ℕ} {L : Type*}

def Rectangular (label : Sign n → Sign n → L) : Prop :=
  ∀ {a b c d}, label a b = label c d → label a d = label a b

def leftSet [DecidableEq L] (label : Sign n → Sign n → L) (z : L) : Finset (Sign n) :=
  Finset.univ.filter (fun a => ∃ b, label a b=z)

def rightSet [DecidableEq L] (label : Sign n → Sign n → L) (z : L) : Finset (Sign n) :=
  Finset.univ.filter (fun b => ∃ a, label a b=z)

def fiber [DecidableEq L] (label : Sign n → Sign n → L) (z : L) : Finset (Sign n × Sign n) :=
  Finset.univ.filter (fun p => label p.1 p.2=z)

theorem fiber_product_at [DecidableEq L] (label : Sign n → Sign n → L) (z : L)
    (cross : ∀ {a b c d}, label a b=z → label c d=z → label a d=z) :
    fiber label z = leftSet label z ×ˢ rightSet label z := by
  ext ⟨a,b⟩
  simp only [fiber,leftSet,rightSet,Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro eq; exact ⟨⟨b,eq⟩,⟨a,eq⟩⟩
  · rintro ⟨⟨b',hb⟩,⟨a',ha⟩⟩
    exact cross hb ha

theorem fiber_product [DecidableEq L] (label : Sign n → Sign n → L)
    (rect : Rectangular label) (z : L) :
    fiber label z = leftSet label z ×ˢ rightSet label z :=
  fiber_product_at label z (fun ab cd => (rect (ab.trans cd.symm)).trans ab)

private theorem fiber_sum [Fintype L] [DecidableEq L] (label : Sign n → Sign n → L)
    (f : L → Sign n × Sign n → ℤ) :
    (∑ z, ∑ p ∈ fiber label z, f z p) = ∑ p, f (label p.1 p.2) p := by
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

def correlation (A B : Finset (Sign n)) (reply : Sign n → Bool) : ℤ :=
  ∑ b ∈ B, sign (reply b) * ∑ a ∈ A, sign (dot a b)

/-- This form also applies to a partial set of transcripts. It charges the
sum of the areas of the rectangles actually used. -/
theorem family_bound [Fintype L] (A B : L → Finset (Sign n)) (reply : Sign n → L → Bool) :
    (∑ z, correlation (A z) (B z) (fun b => reply b z))^2 ≤
      (Fintype.card L : ℤ) * (2:ℤ)^n * ∑ z, ((A z).card:ℤ) * (B z).card := by
  let f z := correlation (A z) (B z) (fun b => reply b z)
  have first : (∑ z, f z)^2 ≤ (Fintype.card L:ℤ) * ∑ z, (f z)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : L => (1:ℤ)) f
  have next : (∑ z, (f z)^2) ≤ ∑ z, (2:ℤ)^n * ((A z).card * (B z).card) :=
    Finset.sum_le_sum (fun z _ => rectangle_bound (A z) (B z) (fun b => reply b z))
  rw [←Finset.mul_sum] at next
  rw [mul_assoc (Fintype.card L:ℤ)]
  exact first.trans (mul_le_mul_of_nonneg_left next (by positivity))

private theorem area_sum [Fintype L] [DecidableEq L] (label : Sign n → Sign n → L)
    (rect : Rectangular label) :
    (∑ z, ((leftSet label z).card:ℤ) * (rightSet label z).card) = ((2:ℤ)^n)^2 := by
  have eq := fiber_sum label (fun _ _ => 1)
  simp_rw [fiber_product label rect] at eq
  simpa [Sign,Fintype.card_fun,pow_two] using eq

theorem correlation_product (A B : Finset (Sign n)) (reply : Sign n → Bool) :
    correlation A B reply = ∑ p ∈ A ×ˢ B, sign (reply p.2) * sign (dot p.1 p.2) := by
  simp only [correlation,Finset.mul_sum,Finset.sum_product]
  rw [Finset.sum_comm]

/-- Correct minus incorrect on all ordered input pairs. -/
def signedSum (label : Sign n → Sign n → L) (reply : Sign n → L → Bool) : ℤ :=
  ∑ p : Sign n × Sign n, sign (reply p.2 (label p.1 p.2)) * sign (dot p.1 p.2)

theorem signed_bound [Fintype L] [DecidableEq L] (label : Sign n → Sign n → L)
    (rect : Rectangular label) (reply : Sign n → L → Bool) :
    (signedSum label reply)^2 ≤ (Fintype.card L:ℤ) * ((2:ℤ)^n)^3 := by
  have bound := family_bound (leftSet label) (rightSet label) reply
  simp_rw [correlation_product,←fiber_product label rect] at bound
  rw [fiber_sum,area_sum label rect] at bound
  calc
    _ ≤ _ := bound
    _ = _ := by ring

def wrong (label : Sign n → Sign n → L) (reply : Sign n → L → Bool) :
    Finset (Sign n × Sign n) :=
  Finset.univ.filter (fun p => reply p.2 (label p.1 p.2) ≠ dot p.1 p.2)

theorem signed_count (label : Sign n → Sign n → L) (reply : Sign n → L → Bool) :
    signedSum label reply = ((2:ℤ)^n)^2 - 2*(wrong label reply).card := by
  have entry (s t : Bool) : sign s * sign t = 1 - 2*(if s≠t then (1:ℤ) else 0) := by
    cases s <;> cases t <;> decide
  simp only [signedSum,entry,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [Finset.sum_boole]
  simp [wrong,Sign,Fintype.card_fun,pow_two]

theorem transcript_rect (D : Dialog (Sign n) h) : Rectangular (transcript D) :=
  fun same => (Crossing.Preparation.rectangle D same).1

abbrev errors (D : Dialog (Sign n) h) (reply : Sign n → Sign h → Bool) :=
  wrong (transcript D) reply

/-- On the uniform pair, the square of the bias is at most `2^h/2^n`.
Everything here is expressed in exact integer counts. -/
theorem bias_sq (D : Dialog (Sign n) h) (reply : Sign n → Sign h → Bool) :
    (((2:ℤ)^n)^2 - 2*(errors D reply).card)^2 ≤ (2:ℤ)^h * ((2:ℤ)^n)^3 := by
  have bound := signed_bound (transcript D) (transcript_rect D) reply
  rw [signed_count] at bound
  simpa [Sign,Crossing.Files.Payload,Fintype.card_fun] using bound

/-- Each two-bit increase in the gap between word length and communication
halves the upper bound on the absolute success bias. -/
theorem dyadic (D : Dialog (Sign n) h) (reply : Sign n → Sign h → Bool)
    (r : ℕ) (small : h+2*r ≤ n) :
    (2^r-1)*2^(2*n) ≤ 2^(r+1)*(errors D reply).card := by
  let N := (2:ℤ)^n
  let scale := (2:ℤ)^r
  let E : ℤ := (errors D reply).card
  have hpow : scale^2*(2:ℤ)^h ≤ N := by
    calc
      _ = (2:ℤ)^(h+2*r) := by rw [pow_add,pow_mul']; dsimp [scale]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) small
  have limited : (scale*(N^2-2*E))^2 ≤ (N^2)^2 := by
    calc
      _ = scale^2*(N^2-2*E)^2 := mul_pow ..
      _ ≤ scale^2*((2:ℤ)^h*N^3) := mul_le_mul_of_nonneg_left (bias_sq D reply) (sq_nonneg _)
      _ = (scale^2*(2:ℤ)^h)*N^3 := by ring
      _ ≤ N*N^3 := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  have enough : (scale-1)*N^2 ≤ 2*scale*E := by
    by_contra no
    have lt := lt_of_not_ge no
    have short : N^2 < scale*(N^2-2*E) := by linarith only [lt]
    exact (not_lt_of_ge limited) (pow_lt_pow_left₀ short (sq_nonneg N) (by decide : 2≠0))
  have z : ((2:ℤ)^r-1)*(2:ℤ)^(2*n) ≤ (2:ℤ)^(r+1)*((errors D reply).card:ℤ) := by
    simpa only [scale,N,E,pow_mul',pow_succ,mul_comm (2^r:ℤ) 2] using enough
  have one : 1≤(2:ℕ)^r := Nat.one_le_pow _ _ (by decide)
  exact_mod_cast z

/-- With at least two fewer communicated bits than local input bits,
at least one quarter of all ordered word pairs give the wrong reply. -/
theorem quarter (D : Dialog (Sign n) h) (reply : Sign n → Sign h → Bool) (small : h+2 ≤ n) :
    2^(2*n) ≤ 4*(errors D reply).card := by
  simpa using dyadic D reply 1 small

/-- At a four-bit shortfall, at least three eighths of pairs give a wrong
answer. Thus two-thirds success requires at least `n-3` exchanged bits. -/
theorem three_eighths (D : Dialog (Sign n) h) (reply : Sign n → Sign h → Bool)
    (small : h+4 ≤ n) : 3*2^(2*n) ≤ 8*(errors D reply).card := by
  simpa using dyadic D reply 2 small

/-- Public randomness is sampled independently of the words. Any uniform
error bound for each deterministic seed gives a fixed pair on which the
mixture has at least the same failure probability. -/
theorem mixed [Fintype S] (D : S → Dialog (Sign n) h)
    (reply : S → Sign n → Sign h → Bool) (weight : S → ℝ)
    (positive : ∀ s, 0 ≤ weight s) (normalized : ∑ s, weight s=1)
    (k l : ℕ) (bound : ∀ s, k*2^(2*n) ≤ l*(errors (D s) (reply s)).card) :
    ∃ a b : Sign n, (k:ℝ) ≤ l * ∑ s,
      if reply s b (transcript (D s) a b) ≠ dot a b then weight s else 0 := by
  let fail (s : S) (p : Sign n × Sign n) : ℝ :=
    if reply s p.2 (transcript (D s) p.1 p.2) ≠ dot p.1 p.2 then weight s else 0
  have mass (s : S) : (∑ p, fail s p) = ((errors (D s) (reply s)).card:ℝ)*weight s := by
    unfold fail
    rw [←Finset.sum_filter]
    simp [wrong]
  have total : (∑ p : Sign n × Sign n, (k:ℝ)) =
      ∑ s, ((k:ℝ)*2^(2*n))*weight s := by
    rw [←Finset.mul_sum,normalized,mul_one,Finset.sum_const,Finset.card_univ]
    simp only [Sign,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul']
    ring
  have average : (∑ p : Sign n × Sign n, (k:ℝ)) ≤ ∑ p, (l:ℝ)*∑ s,fail s p := by
    rw [total]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=(Finset.univ:Finset S))]
    apply Finset.sum_le_sum
    intro s _
    rw [←Finset.mul_sum,mass,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound s) (positive s)
  by_contra no
  push_neg at no
  have each (p : Sign n × Sign n) : (l:ℝ)*(∑ s, fail s p)<k := no p.1 p.2
  exact (not_lt_of_ge average) (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun p _ => each p)

/-- A finite public-coin dialogue with four fewer bits than the word
length fails with probability at least three eighths on some fixed pair. -/
theorem mixed_three_eighths [Fintype S] (D : S → Dialog (Sign n) h)
    (reply : S → Sign n → Sign h → Bool) (weight : S → ℝ)
    (positive : ∀ s, 0 ≤ weight s) (normalized : ∑ s, weight s=1)
    (small : h+4≤n) : ∃ a b : Sign n, (3:ℝ) ≤ 8 * ∑ s,
      if reply s b (transcript (D s) a b) ≠ dot a b then weight s else 0 :=
  mixed D reply weight positive normalized 3 8 (fun s => three_eighths (D s) (reply s) small)

/-- All pairs can be answered exactly as soon as the whole left word fits
in the transcript, and every exact dialogue must meet that budget. -/
theorem exact_iff (n h : ℕ) :
    (∃ (D : Dialog (Sign n) h) (reply : Sign n → Sign h → Bool),
      ∀ a b, reply b (transcript D a b) = dot a b) ↔ n ≤ h := by
  constructor
  · rintro ⟨D,reply,works⟩
    have no : errors D reply = ∅ := by ext p; simp [errors,wrong,works]
    have bound := bias_sq D reply
    rw [no] at bound
    simp only [Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero] at bound
    have prod : (2:ℤ)^n*((2:ℤ)^n)^3 ≤ 2^h*((2:ℤ)^n)^3 := by
      calc _ = (((2:ℤ)^n)^2)^2 := by ring
           _ ≤ _ := bound
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ)<2)).mp
      ((le_of_mul_le_mul_right prod (by positivity)))
  · intro room
    let bit (i : Fin h) (a : Sign n) := if hy : i.val<n then a ⟨i.val,hy⟩ else false
    let read (v : Sign h) (i : Fin n) := v ⟨i.val,i.isLt.trans_le room⟩
    refine ⟨Crossing.Preparation.send bit, (fun b v => dot (read v) b), fun a b => ?_⟩
    rw [Crossing.Preparation.send_transcript]
    have back : read (fun i => bit i a) = a := by funext i; simp [read,bit,i.isLt]
    exact congrArg (dot · b) back

end PhysicalPnp.FixedSearch.DotDialogue
