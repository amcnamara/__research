import PhysicalPnp.FixedSearchDotDialogue

/-! Short transcripts can form rectangles even when the remaining inputs
have arbitrarily long, input-dependent conversations. The `none` fiber
collects those remaining inputs and may be an arbitrary subset of pairs. -/
namespace PhysicalPnp.FixedSearch.DotDialogue

open CubicEncoding (sign)
open scoped BigOperators

variable {n : ℕ} {L : Type*}

def PartialRectangular (label : Sign n → Sign n → Option L) : Prop :=
  ∀ z : L, ∀ {a b c d}, label a b=some z → label c d=some z → label a d=some z

def uncaptured [DecidableEq L] (label : Sign n → Sign n → Option L) :
    Finset (Sign n × Sign n) := Finset.univ.filter (fun p => label p.1 p.2=none)

def outErrors (out : Sign n → Sign n → Bool) : Finset (Sign n × Sign n) :=
  Finset.univ.filter (fun p => out p.1 p.2 ≠ dot p.1 p.2)

def signedOn [DecidableEq L] (label : Sign n → Sign n → Option L)
    (out : Sign n → Sign n → Bool) : ℤ := ∑ p : Sign n × Sign n,
  if label p.1 p.2=none then 0 else sign (out p.1 p.2)*sign (dot p.1 p.2)

private theorem some_sum [Fintype L] [DecidableEq L] (label : Sign n → Sign n → Option L)
    (f : L → Sign n × Sign n → ℤ) :
    (∑ z : L, ∑ p ∈ fiber label (some z), f z p) =
      ∑ p : Sign n × Sign n, (label p.1 p.2).elim 0 (fun z => f z p) := by
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  cases eq : label p.1 p.2 <;> simp

private theorem area_le [Fintype L] [DecidableEq L] (label : Sign n → Sign n → Option L)
    (rect : PartialRectangular label) :
    (∑ z : L, ((leftSet label (some z)).card:ℤ) * (rightSet label (some z)).card)
      ≤ ((2:ℤ)^n)^2 := by
  have area := some_sum label (fun _ _ => 1)
  simp_rw [fiber_product_at label _ (rect _)] at area
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_product,Nat.cast_mul] at area
  rw [area]
  calc
    _ ≤ ∑ _p : Sign n × Sign n, (1:ℤ) := by
      apply Finset.sum_le_sum
      intro p _
      cases label p.1 p.2 <;> simp
    _ = _ := by simp [Sign,Fintype.card_fun,pow_two]

/-- Only the labeled inputs enter this correlation. Their output may
arbitrarily depend on the receiver's word and the particular short label. -/
theorem partial_signed_bound [Fintype L] [DecidableEq L] (label : Sign n → Sign n → Option L)
    (rect : PartialRectangular label) (out : Sign n → Sign n → Bool) (reply : Sign n → L → Bool)
    (agrees : ∀ a b z, label a b=some z → out a b=reply b z) :
    (signedOn label out)^2 ≤ (Fintype.card L:ℤ)*((2:ℤ)^n)^3 := by
  have total : signedOn label out = ∑ z, correlation (leftSet label (some z))
      (rightSet label (some z)) (fun b => reply b z) := by
    simp_rw [correlation_product,←fiber_product_at label _ (rect _)]
    rw [some_sum]
    apply Finset.sum_congr rfl
    intro p _
    cases eq : label p.1 p.2 with
    | none => simp [eq]
    | some z => simp [eq,agrees _ _ _ eq]
  rw [total]
  have bound := family_bound (fun z => leftSet label (some z))
    (fun z => rightSet label (some z)) reply
  calc
    _ ≤ _ := bound
    _ ≤ (Fintype.card L:ℤ)*(2:ℤ)^n*((2:ℤ)^n)^2 :=
      mul_le_mul_of_nonneg_left (area_le label rect) (by positivity)
    _ = _ := by ring

private theorem count_le [DecidableEq L] (label : Sign n → Sign n → Option L)
    (out : Sign n → Sign n → Bool) :
    ((2:ℤ)^n)^2 - 2*(outErrors out).card ≤ signedOn label out + (uncaptured label).card := by
  have all := signed_count (fun a _ : Sign n => a) (fun b a => out a b)
  change (∑ p : Sign n × Sign n, sign (out p.1 p.2)*sign (dot p.1 p.2)) =
    ((2:ℤ)^n)^2-2*(outErrors out).card at all
  have misses : (∑ p : Sign n × Sign n, if label p.1 p.2=none then (1:ℤ) else 0)
      = (uncaptured label).card := Finset.sum_boole _ _
  rw [←all,←misses,signedOn,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  by_cases captured : label p.1 p.2=none
  · cases h : out p.1 p.2 <;> cases j : dot p.1 p.2 <;> simp [captured,sign]
  · simp [captured]

/-- There are at most `2^n/4` distinguished rectangles. At least a quarter
of the input pairs are wrong, counting each unlabeled pair as an additional
half error. Equivalently, an exact protocol must leave at least half of all
pairs outside the distinguished short transcripts. -/
theorem partial_quarter [Fintype L] [DecidableEq L] (label : Sign n → Sign n → Option L)
    (rect : PartialRectangular label) (out : Sign n → Sign n → Bool) (reply : Sign n → L → Bool)
    (agrees : ∀ a b z, label a b=some z → out a b=reply b z)
    (small : 4*Fintype.card L ≤ 2^n) :
    2^(2*n) ≤ 4*(outErrors out).card + 2*(uncaptured label).card := by
  let N := (2:ℤ)^n
  let s := signedOn label out
  have bound : s^2 ≤ (Fintype.card L:ℤ)*N^3 := partial_signed_bound label rect out reply agrees
  have room : 4*(Fintype.card L:ℤ) ≤ (2:ℤ)^n := by exact_mod_cast small
  have sq : (2*s)^2 ≤ (N^2)^2 := by
    calc
      _ = 4*(s^2) := by ring
      _ ≤ 4*((Fintype.card L:ℤ)*N^3) := mul_le_mul_of_nonneg_left bound (by norm_num)
      _ = (4*(Fintype.card L:ℤ))*N^3 := by ring
      _ ≤ N*N^3 := mul_le_mul_of_nonneg_right room (by positivity)
      _ = _ := by ring
  have half : 2*s ≤ N^2 := by
    by_contra no
    have bigger : N^2 < 2*s := lt_of_not_ge no
    exact (not_lt_of_ge sq) (pow_lt_pow_left₀ bigger (sq_nonneg N) (by decide : 2≠0))
  have count : N^2-2*((outErrors out).card:ℤ) ≤ s + (uncaptured label).card := count_le label out
  have conclusion : (2:ℤ)^(2*n) ≤ 4*((outErrors out).card:ℤ)+2*((uncaptured label).card:ℤ) := by
    rw [pow_mul']
    change N^2 ≤ _
    linarith only [half,count]
  exact_mod_cast conclusion

end PhysicalPnp.FixedSearch.DotDialogue
