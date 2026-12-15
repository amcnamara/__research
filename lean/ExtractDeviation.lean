import ExtractPrefix

/-! The list uses majority votes. Count ones on the actual bit strings.
Use a second moment on each coordinate and no independence across coordinates. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


variable {U T J : Type} [Fintype U] [Fintype T] [Nonempty T] [Fintype J]

def majority (v : U → Bit) : Bit :=
  if 2*(univ.filter (fun u => v u = 1)).card ≤ Fintype.card U then 0 else 1

theorem sign_sum (v : U → Bit) :
    (∑ u, sign (v u)) =
      (Fintype.card U : ℝ) - 2 * (univ.filter (fun u => v u = 1)).card := by
  have he (b : Bit) : sign b = 1 - 2*(if b = 1 then 1 else (0:ℝ)) := by
    rcases cases_bit b with rfl|rfl <;> norm_num
  simp_rw [he,sum_sub_distrib,← mul_sum]
  simp [sum_boole]

theorem majority_miss (v : U → Bit) (b : Bit) (miss : majority v ≠ b) :
    (∑ u, sign (v u + b)) ≤ 0 := by
  simp_rw [sign_add,← sum_mul]
  rw [sign_sum]
  let n := (univ.filter (fun u => v u = 1)).card
  unfold majority at miss
  split at miss
  · rename_i h
    have le : 2*(n:ℝ) ≤ Fintype.card U := by exact_mod_cast h
    rcases cases_bit b with rfl|rfl
    · contradiction
    · rw [sign_one,mul_neg_one]; exact neg_nonpos.mpr (sub_nonneg.mpr le)
  · rename_i h
    have le : (Fintype.card U:ℝ) ≤ 2*n := by exact_mod_cast (le_of_not_ge h)
    rcases cases_bit b with rfl|rfl
    · rw [sign_zero,mul_one]; exact sub_nonpos.mpr le
    · contradiction

def spread (X : T → U → ℝ) (c : ℝ) (w : T) :=
  (∑ u, (X w u - c))^2

theorem spread_le (X : T → U → ℝ) (c : ℝ)
    (sq : ∀ w u, X w u * X w u = 1)
    (one : ∀ u, (𝔼 w, X w u) = c)
    (two : ∀ u v, u ≠ v → (𝔼 w, X w u * X w v) = c*c) :
    (𝔼 w, spread X c w) ≤ Fintype.card U := by
  classical
  have pair (u v : U) :
      (𝔼 w, (X w u-c)*(X w v-c)) ≤ if v = u then (1:ℝ) else 0 := by
    have he (w : T) : (X w u-c)*(X w v-c) =
        X w u * X w v - X w u * c - c * X w v + c*c := by ring
    simp_rw [he]
    rw [expect_add_distrib,expect_sub_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
      one,one,Fintype.expect_const]
    split
    · subst v; simp_rw [sq,Fintype.expect_const]; nlinarith [sq_nonneg c]
    · rename_i h; rw [two u v (Ne.symm h)]; linarith
  unfold spread
  simp_rw [pow_two,sum_mul,mul_sum,expect_sum_comm]
  apply le_trans (sum_le_sum (fun u _ => sum_le_sum (fun v _ => pair u v)))
  simp

theorem many_majorities (v : T → J → U → Bit) (a : Word J) (c : ℝ)
    (hc : 0 < c)
    (one : ∀ j u, (𝔼 w, sign (v w j u + a j)) = c)
    (two : ∀ j u u', u ≠ u' →
      (𝔼 w, sign (v w j u + a j) * sign (v w j u' + a j)) = c*c)
    (hs : 4*(Fintype.card J:ℝ) ≤ Fintype.card U*c^2) [Nonempty U] :
    3/4 ≤ 𝔼 w, ind ((fun j => majority (v w j)) = a) := by
  let X := fun j w u => sign (v w j u + a j)
  let n : ℝ := Fintype.card U
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have each (w : T) :
      (1 - ind ((fun j => majority (v w j)) = a)) * (n*c)^2 ≤ ∑ j, spread (X j) c w := by
    by_cases he : (fun j => majority (v w j)) = a
    · rw [ind_yes he,sub_self,zero_mul]
      exact sum_nonneg (fun _ _ => sq_nonneg _)
    obtain ⟨j,hj⟩ : ∃ j, majority (v w j) ≠ a j := by
      by_contra! hx
      exact he (funext hx)
    rw [ind_no he,sub_zero,one_mul]
    apply le_trans _ (single_le_sum (f := fun j => spread (X j) c w)
      (fun _ _ => sq_nonneg _) (mem_univ j))
    have hl : ∑ u, X j w u ≤ 0 := majority_miss _ _ hj
    change _ ≤ (∑ u, (X j w u - c))^2
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
    change _ ≤ (∑ u, X j w u - n*c)^2
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hl (mul_pos hn hc).le]
  have hb := expect_le_expect (s := univ) (fun w _ => each w)
  rw [← expect_mul,expect_sub_distrib,Fintype.expect_const,expect_sum_comm] at hb
  have hm := hb.trans (sum_le_sum fun j _ => spread_le (X j) c (fun _ _ => sign_sq _) (one j) (two j))
  rw [sum_const,nsmul_eq_mul,card_univ] at hm
  apply le_of_mul_le_mul_right _ (show 0 < (n*c)^2 by positivity)
  have hs' : 4*(Fintype.card J:ℝ) ≤ n*c^2 := hs
  change (1-_) * (n*c)^2 ≤ _ * n at hm
  linarith [mul_le_mul_of_nonneg_right hs' hn.le]

#print axioms many_majorities

end
end PublicExtraction
