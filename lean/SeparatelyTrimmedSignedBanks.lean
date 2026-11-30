import Mathlib.Tactic

/-! Disagreement mass for independent draws from two separately trimmed banks. -/

namespace SeparatelyTrimmedSignedBanks

open Finset

private theorem small_ordered {s k c a b : ℝ}
    (hs : 0 ≤ s) (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≤ b) (hbk : b ≤ k) (hbc : b ≤ c)
    (hcomp : k - b ≤ s - c) (hsmall : 2 * c ≤ s) :
    s * (a * (k - b) + (k - a) * b) ≤ 2 * k * c * (s - c) := by
  have hc : 0 ≤ c := le_trans hb hbc
  have hsc : 0 ≤ s - c := by linarith
  by_cases hmid : 2 * b ≤ k
  · have hpair : a * (k - b) + (k - a) * b ≤ 2 * b * (k - b) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hmid)]
    have hmono : s * (b * (k - b)) ≤ k * c * (s - c) := by
      nlinarith only [
        mul_nonneg (mul_nonneg hb hc) (sub_nonneg.mpr hcomp),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hbk) hsc) (sub_nonneg.mpr hbc)]
    nlinarith only [mul_le_mul_of_nonneg_left hpair hs, hmono]
  · have hpair : a * (k - b) + (k - a) * b ≤ k * c := by
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr (le_of_not_ge hmid)),
        mul_nonneg hk (sub_nonneg.mpr hbc)]
    nlinarith only [mul_le_mul_of_nonneg_left hpair hs,
      mul_nonneg (mul_nonneg hk hc) (sub_nonneg.mpr hsmall)]

private theorem small_cut {s k c a b : ℝ}
    (hs : 0 ≤ s) (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hak : a ≤ k) (hbk : b ≤ k) (hac : a ≤ c) (hbc : b ≤ c)
    (hca : k - a ≤ s - c) (hcb : k - b ≤ s - c) (hsmall : 2 * c ≤ s) :
    s * (a * (k - b) + (k - a) * b) ≤ 2 * k * c * (s - c) := by
  rcases le_total a b with hab | hba
  · exact small_ordered hs hk ha hb hab hbk hbc hcb hsmall
  · nlinarith only [small_ordered hs hk hb ha hba hak hac hca hsmall]

/-- The ordered mass cut by one tile, counting both directions. -/
theorem binary_cut {s k c a b : ℝ}
    (hs : 0 ≤ s) (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hak : a ≤ k) (hbk : b ≤ k) (hac : a ≤ c) (hbc : b ≤ c)
    (hca : k - a ≤ s - c) (hcb : k - b ≤ s - c) :
    s * (a * (k - b) + (k - a) * b) ≤ 2 * k * c * (s - c) := by
  by_cases hsmall : 2 * c ≤ s
  · exact small_cut hs hk ha hb hak hbk hac hbc hca hcb hsmall
  · have h := small_cut (s := s) (k := k) (c := s - c) (a := k - a) (b := k - b)
        hs hk (sub_nonneg.mpr hak) (sub_nonneg.mpr hbk) (by linarith) (by linarith)
        hca hcb (by linarith) (by linarith) (by linarith)
    nlinarith only [h]

variable {ι : Type*} [Fintype ι]

def mass (f : ι → ℝ) : ℝ := ∑ i, f i

/-- Common surviving mass times the probability of different tiles.
The definition also gives zero when the common surviving mass is zero. -/
noncomputable def price (a b : ι → ℝ) : ℝ := mass a - (∑ i, a i * b i) / mass a

private theorem term_le_mass (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (i : ι) :
    f i ≤ mass f := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)

private theorem residual_le {a c : ι → ℝ} (h : ∀ i, a i ≤ c i) (i : ι) :
    mass a - a i ≤ mass c - c i := by
  have h' := term_le_mass (fun j => c j - a j) (fun j => sub_nonneg.mpr (h j)) i
  simp only [mass, Finset.sum_sub_distrib] at h' ⊢
  linarith

private theorem sum_right (a b : ι → ℝ) (k : ℝ) :
    (∑ i, a i * (k - b i)) = mass a * k - ∑ i, a i * b i := by
  simp only [mass, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

private theorem sum_left (a b : ι → ℝ) (k : ℝ) :
    (∑ i, (k - a i) * b i) = k * mass b - ∑ i, a i * b i := by
  simp only [mass, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

theorem cleared {a b c : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hac : ∀ i, a i ≤ c i) (hbc : ∀ i, b i ≤ c i) (heq : mass a = mass b) :
    mass c * (mass a * mass a - ∑ i, a i * b i) ≤
      mass a * (mass c * mass c - ∑ i, c i * c i) := by
  have hc (i : ι) : 0 ≤ c i := (ha i).trans (hac i)
  have hs : 0 ≤ mass c := Finset.sum_nonneg (fun i _ => hc i)
  have hk : 0 ≤ mass a := Finset.sum_nonneg (fun i _ => ha i)
  have hcut (i : ι) :=
    binary_cut hs hk (ha i) (hb i) (term_le_mass a ha i)
      (heq ▸ term_le_mass b hb i) (hac i) (hbc i)
      (residual_le hac i) (heq ▸ residual_le hbc i)
  have hall := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hcut i)
  have separated :
      mass c * (∑ i, (a i * (mass a - b i) + (mass a - a i) * b i)) ≤
        (2 * mass a) * (∑ i, c i * (mass c - c i)) := by
    simpa only [Finset.mul_sum, mul_assoc] using hall
  rw [Finset.sum_add_distrib, sum_right, sum_left, sum_right, ← heq] at separated
  nlinarith only [separated]

private theorem self_price_nonneg (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ price c c := by
  have hs : 0 ≤ mass c := Finset.sum_nonneg (fun i _ => hc i)
  rcases eq_or_lt_of_le hs with h | h
  · simp [price, ← h]
  · have hsum := Finset.sum_nonneg (s := (Finset.univ : Finset ι))
        (fun i _ => mul_nonneg (hc i) (sub_nonneg.mpr (term_le_mass c hc i)))
    rw [sum_right] at hsum
    exact sub_nonneg.mpr ((div_le_iff₀ h).mpr (by linarith))

/-- Independently trimmed banks of equal surviving mass have at most the
unnormalized disagreement price of their common coordinatewise envelope. -/
theorem disagreement_le {a b c : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hac : ∀ i, a i ≤ c i) (hbc : ∀ i, b i ≤ c i) (heq : mass a = mass b) :
    price a b ≤ price c c := by
  have hk : 0 ≤ mass a := Finset.sum_nonneg (fun i _ => ha i)
  rcases eq_or_lt_of_le hk with hzero | hkpos
  · simpa [price, ← hzero] using self_price_nonneg c (fun i => (ha i).trans (hac i))
  · have hks : mass a ≤ mass c := Finset.sum_le_sum (fun i _ => hac i)
    have hspos := hkpos.trans_le hks
    have h := cleared ha hb hac hbc heq
    have hfrac : (mass a * mass a - ∑ i, a i * b i) / mass a ≤
        (mass c * mass c - ∑ i, c i * c i) / mass c :=
      (div_le_div_iff₀ hkpos hspos).mpr (by nlinarith only [h])
    simpa only [price, sub_div, mul_div_cancel_right₀ _ hkpos.ne',
      mul_div_cancel_right₀ _ hspos.ne'] using hfrac

/-- Every ordered pair of different tiles, with its full product multiplicity. -/
theorem ordered_pairs [DecidableEq ι] (a b : ι → ℝ) (heq : mass a = mass b) :
    (∑ i, ∑ j ∈ (Finset.univ.erase i), a i * b j) / mass a = price a b := by
  have hrow (i : ι) : (∑ j ∈ (Finset.univ.erase i), a i * b j) =
      a i * (mass b - b i) := by
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    rfl
  simp_rw [hrow]
  rw [← heq, sum_right]
  by_cases h : mass a = 0
  · simp [price, h]
  · simp only [price, sub_div, mul_div_cancel_right₀ _ h]

theorem off_diagonal_le [DecidableEq ι] {a b c : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hac : ∀ i, a i ≤ c i) (hbc : ∀ i, b i ≤ c i) (heq : mass a = mass b) :
    (∑ i, ∑ j ∈ (Finset.univ.erase i), a i * b j) / mass a ≤
      (∑ i, ∑ j ∈ (Finset.univ.erase i), c i * c j) / mass c := by
  rw [ordered_pairs a b heq, ordered_pairs c c rfl]
  exact disagreement_le ha hb hac hbc heq

/-- Opposite singleton trims keep all of the disagreement price and double the
conditional disagreement probability. Coordinates are actual masses. -/
theorem opposite_singletons :
    let c : Fin 2 → ℝ := ![1, 1]
    let a : Fin 2 → ℝ := ![1, 0]
    let b : Fin 2 → ℝ := ![0, 1]
    price a b = 1 ∧ price c c = 1 ∧ price a b / mass a = 1 ∧ price c c / mass c = 1 / 2 := by
  norm_num [price, mass, Fin.sum_univ_two]

def distinct_exposed_pairs (changed : Finset (Fin 5)) : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter (fun p => (p.1 ∈ changed ∨ p.2 ∈ changed) ∧ p.1 ≠ p.2)

set_option maxRecDepth 10000 in
theorem five_pair_count : ∀ changed : Finset (Fin 5),
    (distinct_exposed_pairs changed).card = 25 - (5 - changed.card)^2 - changed.card := by
  decide

theorem five_incidence_bound (b : ℕ) (hb : b ≤ 5) :
    25 - (5 - b)^2 - b ≤ 8 * b := by
  interval_cases b <;> decide

theorem exposed_pairs_le (changed : Finset (Fin 5)) :
    (distinct_exposed_pairs changed).card ≤ 8 * changed.card := by
  rw [five_pair_count]
  exact five_incidence_bound _ (by simpa using Finset.card_le_univ changed)

#print axioms binary_cut
#print axioms cleared
#print axioms disagreement_le
#print axioms ordered_pairs
#print axioms off_diagonal_le
#print axioms opposite_singletons
#print axioms five_pair_count
#print axioms five_incidence_bound
#print axioms exposed_pairs_le

end SeparatelyTrimmedSignedBanks
