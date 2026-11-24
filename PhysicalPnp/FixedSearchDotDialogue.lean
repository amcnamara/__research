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

theorem fiber_product [DecidableEq L] (label : Sign n → Sign n → L)
    (rect : Rectangular label) (z : L) :
    fiber label z = leftSet label z ×ˢ rightSet label z := by
  ext ⟨a,b⟩
  simp only [fiber,leftSet,rightSet,Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro eq; exact ⟨⟨b,eq⟩,⟨a,eq⟩⟩
  · rintro ⟨⟨b',hb⟩,⟨a',ha⟩⟩
    exact (rect (a:=a) (d:=b) (hb.trans ha.symm)).trans hb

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

private theorem correlation_product (A B : Finset (Sign n)) (reply : Sign n → Bool) :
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

/-- With at least two fewer communicated bits than local input bits,
at least one quarter of all ordered word pairs give the wrong reply. -/
theorem quarter (D : Dialog (Sign n) h) (reply : Sign n → Sign h → Bool) (small : h+2 ≤ n) :
    2^(2*n) ≤ 4*(errors D reply).card := by
  have hpow : 4*(2:ℤ)^h ≤ (2:ℤ)^n := by
    have le := (pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) small)
    rw [pow_add] at le
    norm_num at le
    simpa only [mul_comm (4:ℤ)] using le
  let N := (2:ℤ)^n
  let E : ℤ := (errors D reply).card
  have bound : (N^2-2*E)^2 ≤ (2:ℤ)^h*N^3 := bias_sq D reply
  have limited : 4*(N^2-2*E)^2 ≤ N^2*N^2 := by
    calc
      _ ≤ 4*((2:ℤ)^h*N^3) := by linarith
      _ = (4*(2:ℤ)^h)*N^3 := by ring
      _ ≤ N*N^3 := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  have enough : N^2 ≤ 4*E := by
    by_contra short
    have lt : 4*E < N^2 := lt_of_not_ge short
    have small' : N^2 < 2*(N^2-2*E) := by linarith only [lt]
    have sq := pow_lt_pow_left₀ small' (sq_nonneg N) (by decide : 2≠0)
    nlinarith only [sq,limited]
  have result : (2:ℤ)^(2*n) ≤ 4*((errors D reply).card:ℤ) := by
    simpa only [N,E,pow_mul'] using enough
  exact_mod_cast result

end PhysicalPnp.FixedSearch.DotDialogue
