import Mathlib.Tactic

/- A regional score f on nonempty sets is charged against a decreasing population.
   At zero its value is zero. No independence among the deleted elements is used
   in the upper bound. -/
namespace HarmonicWitnessDeletion
open Finset

noncomputable def pot (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, f (i+1) / (↑(i+1 : ℕ) : ℝ)

theorem charge (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hd : ∀ i j, 0 < i → i ≤ j → f j ≤ f i)
    (n k : ℕ) (h : k ≤ n) :
    ((n : ℝ) - k) * (f n / n) ≤ pot f n - pot f k := by
  induction h using Nat.decreasingInduction with
  | self => simp
  | of_succ k hk ih =>
    have step : f n / (n : ℝ) ≤ f (k+1) / (↑(k+1 : ℕ) : ℝ) :=
      div_le_div₀ (hf _) (hd (k+1) n (by omega) hk) (by positivity) (by exact_mod_cast hk)
    have eq : pot f (k+1) = pot f k + f (k+1) / (↑(k+1 : ℕ) : ℝ) := by
      rw [pot, sum_range_succ]; rfl
    rw [eq] at ih
    push_cast at ih step
    linarith

theorem step {α : Type} (s : Finset α) (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hz : f 0 = 0)
    (hd : ∀ i j, 0 < i → i ≤ j → f j ≤ f i)
    (n : ℕ) (k : α → ℕ) (hk : ∀ a, k a ≤ n) (e : ℝ)
    (del : e * n ≤ ∑ a ∈ s, p a * ((n : ℝ) - k a)) :
    e * f n ≤ ∑ a ∈ s, p a * (pot f n - pot f (k a)) := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp [show ∀ a, k a = 0 from fun a => Nat.eq_zero_of_le_zero (hk a), hz]
  calc
    _ = (e * n) * (f n / n) := by field_simp; ring
    _ ≤ (∑ a ∈ s, p a * ((n : ℝ) - k a)) * (f n / n) :=
      mul_le_mul_of_nonneg_right del (div_nonneg (hf _) (by positivity))
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun a _ => by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (charge f hf hd n (k a) (hk a)) (hp a)

theorem occupation (h : ℕ) (e : ℝ) (S V : ℕ → ℝ)
    (bound : ∀ i < h, e * S i ≤ V i - V (i+1)) :
    e * (∑ i ∈ range h, S i) ≤ V 0 - V h := by
  rw [mul_sum, ← sum_range_sub']
  exact sum_le_sum fun i hi => bound i (mem_range.mp hi)

/-- If a thinning passes from above j to below j, at least two of any fixed
    j+1 members of the old set have been deleted. -/
theorem skip {α : Type} [DecidableEq α] (u v : Finset α) (j : ℕ)
    (hu : u.card = j + 1) (hv : v.card < j) :
    ∃ a ∈ u, ∃ b ∈ u, a ≠ b ∧ a ∉ v ∧ b ∉ v := by
  have h : 1 < (u \ v).card := by
    have := card_le_card (inter_subset_right (s₁ := u) (s₂ := v))
    have := card_sdiff_add_card_inter u v
    omega
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp h
  exact ⟨a, (mem_sdiff.mp ha).1, b, (mem_sdiff.mp hb).1, ne,
    (mem_sdiff.mp ha).2, (mem_sdiff.mp hb).2⟩

end HarmonicWitnessDeletion
