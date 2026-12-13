import Mathlib.Tactic

namespace TwoConstantPrism
variable {ι : Type}

def Full (f : Equiv.Perm ι) : Prop := ∀ i j, ∃ k : ℕ, (⇑f)^[k] i = j

/-- The first monochromatic pair in the indicated color forces a whole cycle. -/
theorem propagate {f : Equiv.Perm ι} (hf : Full f)
    {x : ι → ℕ} {b : ℕ} (step : ∀ i, x i = b → x (f i) = b → x (f (f i)) = b)
    (i : ι) (h : x i = b) (h' : x (f i) = b) : ∀ j, x j = b := by
  have reach : ∀ k : ℕ, x ((⇑f)^[k] i) = b ∧ x (f ((⇑f)^[k] i)) = b := by
    intro k
    induction k with
    | zero => exact ⟨h,h'⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.2, step _ ih.1 ih.2⟩
  intro j
  obtain ⟨k,rfl⟩ := hf i j
  exact (reach k).1

/-- Two cyclic orders with at least one second step in the other order.
    These are the truth conditions of the two sets of literal triples. -/
theorem equality [Fintype ι] {f g : Equiv.Perm ι} (hf : Full f) (hg : Full g)
    (cross : ∃ i, g i = f (f i)) (x : ι → ℕ) (bit : ∀ i, x i ≤ 1)
    (pos : ∀ i, x i = 1 → x (f i) = 1 → x (f (f i)) = 1)
    (neg : ∀ i, x i = 0 → x (g i) = 0 → x (g (g i)) = 0) :
    (∀ i, x i = 0) ∨ ∀ i, x i = 1 := by
  classical
  by_contra! h
  have a : ∀ i, x i + x (f i) ≤ 1 := by
    intro i
    obtain ⟨j,hj⟩ := h.2
    have block : ¬(x i = 1 ∧ x (f i) = 1) :=
      fun hv => hj (propagate hf pos i hv.1 hv.2 j)
    have hi := bit i
    have := bit (f i)
    omega
  have b : ∀ i, 1 ≤ x i + x (g i) := by
    intro i
    obtain ⟨j,hj⟩ := h.1
    have block : ¬(x i = 0 ∧ x (g i) = 0) :=
      fun hv => hj (propagate hg neg i hv.1 hv.2 j)
    omega
  have same : ∀ i, x i + x (f i) = x i + x (g i) := by
    intro i
    by_contra ne
    have lt : ∑ j, (x j + x (f j)) < ∑ j, (x j + x (g j)) :=
      Finset.sum_lt_sum (fun j _ => (a j).trans (b j))
        ⟨i,Finset.mem_univ i,lt_of_le_of_ne ((a i).trans (b i)) ne⟩
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp f x, Equiv.sum_comp g x] at lt
    exact lt_irrefl _ lt
  have alt : ∀ i, x i + x (f i) = 1 := fun i =>
    le_antisymm (a i) (by rw [same]; exact b i)
  obtain ⟨i,hi⟩ := cross
  have eq := same i
  rw [hi] at eq
  have := alt (f i)
  omega

/-- Left and right endpoints of the certified probability interval. -/
theorem midpoint {lo hi coin target δ : ℚ}
    (left : 2/3 ≤ lo) (right : hi ≤ 1 - 8*δ) (small : 0 < δ)
    (roundLo : (lo + hi)/2 - δ ≤ coin) (roundHi : coin ≤ (lo + hi)/2)
    (lower : lo - δ ≤ target) (upper : target ≤ hi + δ) :
    |coin - target| < 1/6 := by
  rw [abs_lt]
  constructor <;> linarith

/-- A smaller error separates the two promise cases with a measurable margin. -/
theorem gap {p q ε : ℚ} (_positive : 0 < ε)
    (lo : p ≤ 2/3 + ε/2) (hi : 1 - ε/2 ≤ q) (x y : ℚ)
    (xerr : |x-p| ≤ 1/6-ε) (yerr : |y-q| ≤ 1/6-ε) :
    x ≤ 5/6-ε/2 ∧ 5/6+ε/2 ≤ y := by
  rw [abs_le] at xerr yerr
  constructor <;> linarith

#print axioms propagate
#print axioms equality
#print axioms midpoint
#print axioms gap
end TwoConstantPrism
