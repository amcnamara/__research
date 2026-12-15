import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Fintype Finset ContinuousLinearMap
open scoped RealInnerProductSpace NNReal

/-!
The yes outcome at a transcript of an interactive equality protocol.
The communication tree can choose the speaker at a node and the owner
of the answer at a leaf. For the operator estimate we need only the
products of local contractions along each accepting path, commuting
between parties. A complex Hilbert space is viewed as real throughout.

The scalar quantities are unnormalised sums. In particular the two
normalising factors for the diagonal and all pairs cancel.
-/
namespace EqualityLeaves

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

structure Leaf (I H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] where
  a : I → H →L[ℝ] H
  b : I → H →L[ℝ] H
  left : ∀ i x, ‖a i x‖ ≤ ‖x‖
  right : ∀ j x, ‖b j x‖ ≤ ‖x‖
  swap : ∀ i j x, b j (a i x) = a i (b j x)
  swapAdj : ∀ i j x, b j (adjoint (a i) x) = adjoint (a i) (b j x)

namespace Leaf

variable (L : Leaf I H)

noncomputable def effect : H →L[ℝ] H := ∑ i, (adjoint (L.a i)).comp (L.a i)

noncomputable def prob (w : H) (i j : I) : ℝ := ‖L.b j (L.a i w)‖ ^ 2

theorem form (x y : H) :
    ⟪L.effect x, y⟫ = ∑ i, ⟪L.a i x, L.a i y⟫ := by
  simp only [effect, ContinuousLinearMap.sum_apply, sum_inner, comp_apply, adjoint_inner_left]

theorem through (j : I) (x : H) :
    L.b j (L.effect x) = L.effect (L.b j x) := by
  simp only [effect, ContinuousLinearMap.sum_apply, comp_apply, map_sum, L.swapAdj, L.swap]

/-- The decomposition exists even on an infinite-dimensional Hilbert space. -/
theorem split (w : H) {t : ℝ} (ht : 0 < t) :
    ∃ y z : H, w = y + z ∧ L.effect y = t • z := by
  let R := L.effect + t • (1 : H →L[ℝ] H)
  have hR : IsUnit R := by
    apply isUnit_of_forall_le_norm_inner_map R (c := ⟨t, ht.le⟩) ht
    intro x
    change ‖x‖ ^ 2 * t ≤ ‖⟪R x, x⟫‖
    simp only [R, add_apply, one_apply, smul_apply, Real.norm_eq_abs, inner_add_left,
      real_inner_smul_left, L.form, real_inner_self_eq_norm_sq]
    rw [mul_comm]
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (le_abs_self _)
  obtain ⟨y, hy⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hR).2 (t • w)
  refine ⟨y, w-y, (add_sub_cancel _ _).symm, ?_⟩
  rw [smul_sub, eq_sub_iff_add_eq]
  simpa only [R, add_apply, smul_apply, one_apply] using hy

omit [CompleteSpace H] in
private theorem lower (x y : H) : 4 * ⟪x,y⟫ ≤ ‖x+y‖^2 := by
  have h := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real]
  linarith

/-- Arithmetic-geometric comparison, with unnormalised left and right sums. -/
theorem weighted (w : H) {t : ℝ} (ht : 0 < t) :
    2 * t * (∑ i, L.prob w i i) ≤ t^2 * ‖w‖^2 + ∑ i, ∑ j, L.prob w i j := by
  obtain ⟨y,z,hw,he⟩ := L.split w ht
  have hL : 4 * (∑ i, ‖L.a i y‖^2) ≤ t * ‖w‖^2 := by
    have h := congrArg (fun v => ⟪v,y⟫) he
    simp only [L.form, real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_comm y z] at h
    rw [hw, h, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lower y z) ht.le
  have hR : 4 * t * (∑ j, ‖L.b j z‖^2) ≤ ∑ i, ∑ j, L.prob w i j := by
    rw [sum_comm, Finset.mul_sum]
    apply sum_le_sum
    intro j _
    have h := congrArg (fun v => ⟪v, L.b j z⟫) (L.through j y).symm
    simp only [L.form, he, map_smul, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    rw [mul_assoc, ← h, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [prob, hw, L.swap, map_add, map_add]
    exact lower _ _
  have hD : (∑ i, L.prob w i i) ≤ 2 * (∑ i, ‖L.a i y‖^2) + 2 * (∑ i, ‖L.b i z‖^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [prob, hw, map_add, map_add, L.swap i i z]
    have h := (norm_add_le _ _).trans (add_le_add (L.right i (L.a i y)) (L.left i (L.b i z)))
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖L.a i y‖ - ‖L.b i z‖)]
  nlinarith only [hR, mul_le_mul_of_nonneg_left hD ht.le, mul_le_mul_of_nonneg_left hL ht.le]

theorem bound (w : H) (hw : ‖w‖ = 1) :
    (∑ i, L.prob w i i)^2 ≤ ∑ i, ∑ j, L.prob w i j := by
  have h : 0 ≤ ∑ i, L.prob w i i := sum_nonneg fun _ _ => sq_nonneg _
  rcases h.eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have b := L.weighted w h
  rw [hw] at b
  nlinarith only [b]

end Leaf

variable {T : Type*} [Fintype T]

/-- Every leaf family. No common laboratory dimension or fixed speaking order. -/
theorem allLeaves (L : T → Leaf I H) (w : H) (hw : ‖w‖ = 1) :
    (∑ i, ∑ l, (L l).prob w i i)^2 ≤
      (Fintype.card T : ℝ) * ∑ i, ∑ j, ∑ l, (L l).prob w i j := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : T => (1:ℝ))
    (fun l => ∑ i, (L l).prob w i i)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at cs
  rw [sum_comm]
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h := sum_le_sum (s := univ) fun l _ => (L l).bound w hw
  apply h.trans
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

/-- Finite lower bound for worst-case error in terms of the number of transcripts. -/
theorem smallError [Nonempty I] (L : T → Leaf I H) (w : H) (hw : ‖w‖ = 1)
    {ε : ℝ} (he0 : 0 ≤ ε) (he : ε ≤ 1)
    (diag : ∀ i, 1 - ε ≤ ∑ l, (L l).prob w i i)
    (off : ∀ i j, j ≠ i → ∑ l, (L l).prob w i j ≤ ε) :
    (Fintype.card I : ℝ) * (1 - ε)^2 ≤
      (Fintype.card T : ℝ) * (1 + ((Fintype.card I : ℝ) - 2)*ε) := by
  classical
  let n : ℝ := Fintype.card I
  let m : ℝ := Fintype.card T
  let p := fun i j => ∑ l, (L l).prob w i j
  let s := ∑ i, p i i
  have hn : 0 < n := by unfold n; positivity
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hs : n*(1-ε) ≤ s := by
    have h := sum_le_sum (s := univ) fun i _ => diag i
    simpa only [n, sum_const, card_univ, nsmul_eq_mul] using h
  have hs0 : 0 ≤ s := le_trans (mul_nonneg hn.le (by linarith)) hs
  have mass : (∑ i, ∑ j, p i j) ≤ s + n*(n-1)*ε := by
    have row : ∀ i, ∑ j, p i j ≤ p i i + (n-1)*ε := by
      intro i
      rw [← add_sum_erase _ _ (mem_univ i)]
      refine add_le_add le_rfl ?_
      apply le_trans (sum_le_sum (s := univ.erase i) fun j hj => off i j (mem_erase.mp hj).1)
      rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul, Nat.cast_sub
        (Fintype.card_pos_iff.mpr ‹Nonempty I› : 1 ≤ Fintype.card I), Nat.cast_one]
    have h := sum_le_sum (s := univ) fun i _ => row i
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
    rwa [mul_assoc]
  have hh : s^2 ≤ m*(s + n*(n-1)*ε) :=
    (allLeaves L w hw).trans (mul_le_mul_of_nonneg_left mass hm)
  have h1 : 1 ≤ n := by
    unfold n
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I› : 1 ≤ Fintype.card I)
  have hd := mul_nonneg (mul_nonneg hn.le (sub_nonneg.mpr h1)) he0
  have eq : n*(1-ε) + n*(n-1)*ε = n*(1+(n-2)*ε) := by ring
  have hbound : (n*(1-ε))^2 ≤ m*(n*(1-ε) + n*(n-1)*ε) := by
    by_cases hle : n*(1-ε) ≤ m
    · nlinarith only [mul_nonneg hm hd,
        mul_le_mul_of_nonneg_right hle (mul_nonneg hn.le (sub_nonneg.mpr he))]
    · nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hs)
        (show 0 ≤ s + n*(1-ε) - m by linarith)]
  rw [eq] at hbound
  change n*(1-ε)^2 ≤ m*(1+(n-2)*ε)
  apply le_of_mul_le_mul_left _ hn
  nlinarith only [hbound]

theorem exactNames [Nonempty I] (L : T → Leaf I H) (w : H) (hw : ‖w‖ = 1)
    (diag : ∀ i, 1 ≤ ∑ l, (L l).prob w i i)
    (off : ∀ i j, j ≠ i → ∑ l, (L l).prob w i j ≤ 0) :
    Fintype.card I ≤ Fintype.card T := by
  have q := smallError L w hw (ε := 0) le_rfl zero_le_one (by simpa using diag) off
  simpa using q

/-- The one-bit case uses both complementary Alice effects. With y = √(2 f)
set b = (2/3)y. Split the input using b on the right and 1-b on the left. -/
theorem binaryRemainder {y : ℝ} (hy : 0 ≤ y) :
    3 * (y^2/2) * (1-2*y/3)^2 ≤
       (1-y^2/2)/3 + (4/3)*(y^2/2-1/2)^3 := by
  have h : 0 ≤ y^2-y+1 := by nlinarith only [sq_nonneg (2*y-1)]
  apply sub_nonneg.mp
  refine le_of_le_of_eq
    (show 0 ≤ (y-1)^2 * ((y^2 - 1)^2 + 2*y*(y^2-y+1))/6 by positivity) ?_
  ring

theorem oneBit {n s b ε : ℝ} (hn : 8 ≤ n) (hd : 1-ε ≤ s)
    (hf : n*b ≤ s+(n-1)*ε) (h : s - 4*b/3 ≤ 1/3) :
    1/4 ≤ ε := by
  by_contra! hc
  nlinarith only [hf, mul_le_mul_of_nonneg_left h (show 0 ≤ n by linarith),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 3*n-4 by linarith),
    mul_pos (show 0 < 7*n-8 by linarith) (sub_pos.mpr hc), hn]

theorem moreBits {n m ε : ℝ} (hm : 4 ≤ m) (hn : 4*m ≤ n)
    (he : 0 ≤ ε) (h : n*(1-ε)^2 ≤ m*(1+(n-2)*ε)) :
    1 < 2*m*ε := by
  by_contra! hc
  have hp : 0 ≤ n := by linarith
  have ha : 8*ε ≤ 1 := by nlinarith only [hc, mul_le_mul_of_nonneg_right hm he]
  by_cases hh : ε = 0
  · rw [hh] at h
    linarith
  nlinarith only [hn, h, mul_le_mul_of_nonneg_left hc hp, mul_le_mul_of_nonneg_left ha hp,
    mul_nonneg hp (sq_nonneg ε), mul_pos (show 0 < m by linarith) (lt_of_le_of_ne he (Ne.symm hh))]

end EqualityLeaves

#print axioms EqualityLeaves.Leaf.split
#print axioms EqualityLeaves.Leaf.weighted
#print axioms EqualityLeaves.Leaf.bound
#print axioms EqualityLeaves.allLeaves
#print axioms EqualityLeaves.smallError
#print axioms EqualityLeaves.exactNames
#print axioms EqualityLeaves.binaryRemainder
#print axioms EqualityLeaves.oneBit
#print axioms EqualityLeaves.moreBits
