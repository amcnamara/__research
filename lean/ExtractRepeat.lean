import ExtractPrefix

/-! Deterministic first success on lists, followed by amplification on
a literal product of independent finite tapes. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


variable {A W T : Type}

def first (f : A → Option W) : List A → Option W
  | [] => none
  | x :: xs => match f x with
    | some y => some y
    | none => first f xs

theorem first_none (f : A → Option W) (xs : List A) :
    first f xs = none ↔ ∀ a ∈ xs, f a = none := by
  induction xs with
  | nil => simp [first]
  | cons a xs ih =>
    cases ha : f a with
    | some y => simp [first,ha]
    | none => simp [first,ha,ih]

theorem first_some (f : A → Option W) (xs : List A) {y : W}
    (h : first f xs = some y) : ∃ a ∈ xs, f a = some y := by
  induction xs with
  | nil => simp [first] at h
  | cons a xs ih =>
    cases ha : f a with
    | some z => exact ⟨a,by simp,by simpa [first,ha] using h⟩
    | none =>
      obtain ⟨i,hi,he⟩ := ih (by simpa [first,ha] using h)
      exact ⟨i,by simp [hi],he⟩

def test (verify : W → Bool) (y : W) : Option W :=
  if verify y then some y else none

theorem test_some (verify : W → Bool) (y z : W) (h : test verify y = some z) :
    verify z = true := by
  unfold test at h
  split at h
  · cases h; assumption
  · contradiction

def amplify {r : ℕ} (f : T → Option W) (tape : Fin r → T) : Option W :=
  first (fun i => f (tape i)) (List.finRange r)

def found (x : Option W) := ind (x ≠ none)

theorem amplify_sound {r : ℕ} (f : T → Option W) (tape : Fin r → T)
    (check : W → Bool) (ok : ∀ t y, f t = some y → check y = true)
    (y : W) (h : amplify f tape = some y) : check y = true := by
  obtain ⟨i,_,hi⟩ := first_some _ _ h
  exact ok (tape i) y hi

variable [Fintype T] [Nonempty T]

theorem failed_all (f : T → Option W) (r : ℕ) :
    1 - (𝔼 w : Fin r → T, found (amplify f w)) = (1 - 𝔼 t, found (f t))^r := by
  have hp (w : Fin r → T) :
      1 - found (amplify f w) = ∏ i, (1 - found (f (w i))) := by
    have hv : amplify f w = none ↔ ∀ i, f (w i) = none := by
      simp [amplify,first_none,List.mem_finRange]
    by_cases h : ∀ i, f (w i) = none
    · simp [found,h,hv.mpr h]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [prod_eq_zero (mem_univ i) (by simp [found,hi])]
      simp [found,mt hv.mp h]
  have hsub {D : Type} [Fintype D] [Nonempty D] (g : D → ℝ) :
      1 - (𝔼 x, g x) = 𝔼 x, (1 - g x) := by rw [expect_sub_distrib,Fintype.expect_const]
  rw [hsub,hsub (D := T)]
  simp_rw [hp]
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,
    ← Fintype.prod_sum (κ := fun _ : Fin r => T) (fun _ t => 1 - found (f t))]
  simp [Fintype.card_fun,div_pow]

theorem enough_repeats (x : ℝ) (hu : x ≤ 1) (r : ℕ) :
    (1+r*x)*(1-x)^r ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    push_cast
    rw [pow_succ,← mul_assoc,mul_right_comm]
    have he : (1+((r:ℝ)+1)*x)*(1-x) ≤ 1+r*x := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg x)]
    exact (mul_le_mul_of_nonneg_right he (pow_nonneg (sub_nonneg.mpr hu) r)).trans ih

theorem amplify_half (f : T → Option W) (r : ℕ) (many : 1 ≤ r * 𝔼 t, found (f t)) :
    1/2 ≤ 𝔼 w : Fin r → T, found (amplify f w) := by
  let x := 𝔼 t, found (f t)
  have hu : x ≤ 1 := expect_le univ_nonempty (fun _ _ => ind_le _)
  have he : 2*(1-x)^r ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show 2 ≤ 1+r*x by change 1 ≤ r*x at many; linarith)
      (pow_nonneg (sub_nonneg.mpr hu) r)).trans (enough_repeats _ hu r)
  change 2*(1-𝔼 t, found (f t))^r ≤ 1 at he
  rw [← failed_all f r] at he
  linarith

#print axioms amplify_half
end
end PublicExtraction
