import ExposedFibreSquares

/-! Scoring a field value after the public seed is known. The table may
depend jointly on the seed, all the clauses, and the position. -/
namespace ExposedProgramScores
open Finset

variable {H A Y : Type*} [Fintype H] [Fintype A] [Fintype Y]

/-- One centered bin, against a distinct column or itself. -/
theorem oneBin (w x y : H → ℝ) (p q : ℝ) (unit : ∑ h, w h = 1)
    (left : ∑ h, w h * x h = p) (right : ∑ h, w h * y h = p)
    (joint : ∑ h, w h * x h * y h = q) :
    ∑ h, w h * (x h-p) * (y h-p) = q-p^2 := by
  simp_rw [show ∀ h, w h * (x h-p) * (y h-p) =
    w h*x h*y h - w h*x h*p - w h*y h*p + w h*(p*p) from fun h => by ring]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
    ← sum_mul, joint, left, right, unit]
  ring

/-- The only independence used is at distinct candidates and the same bin.
Scores are signed, and need not be individually calibrated predictions. -/
theorem scores (w : H → ℝ) (p : A → ℝ) (z : Y → H → A → ℝ)
    (f : H × A → ℝ) (nn : ∀ h, 0 ≤ w h) (unit : ∑ h, w h = 1)
    (mean : ∀ i a, ∑ h, w h * z i h a = p a)
    (bit : ∀ i h a, z i h a * z i h a = z i h a)
    (pair : ∀ i j, i ≠ j → ∀ a, ∑ h, w h * z i h a * z j h a = (p a)^2)
    (ν : ℝ) (nu : ∑ a, (p a-(p a)^2) = ν) (pos : 0 < ν)
    (s : Y → ℝ)
    (defn : ∀ i, ∑ x : H × A, w x.1 * (z i x.1 x.2 - p x.2) * f x = s i) :
    ∑ i, (s i)^2 ≤ ν * ∑ x : H × A, w x.1 * (f x)^2 := by
  let d (i : Y) (x : H × A) := z i x.1 x.2 - p x.2
  let W (x : H × A) := w x.1
  have self (i : Y) : ∑ x, W x * d i x * d i x = ν := by
    rw [Fintype.sum_prod_type_right, ← nu]
    refine sum_congr rfl fun a _ => ?_
    apply oneBin w (fun h => z i h a) (fun h => z i h a) (p a) (p a)
      unit (mean i a) (mean i a)
    simpa only [mul_assoc, bit] using mean i a
  have off (i j : Y) (ne : i ≠ j) : ∑ x, W x * d i x * d j x = 0 := by
    rw [Fintype.sum_prod_type_right]
    refine sum_eq_zero fun a _ => ?_
    exact (oneBin w (fun h => z i h a) (fun h => z j h a) (p a) ((p a)^2)
      unit (mean i a) (mean j a) (pair i j ne a)).trans (sub_self _)
  let g (i : Y) (x : H × A) := d i x * (s i / ν)
  have gram (i j : Y) : ∑ x, W x * g i x * g j x =
      (∑ x, W x * d i x * d j x) * (s i / ν * (s j / ν)) := by
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by unfold g; ring
  have diag (i : Y) : ∑ x, W x * g i x * g i x = (s i)^2 / ν := by
    rw [gram, self]
    field_simp
    ring
  have hit (i : Y) : ∑ x, W x * g i x * f x = ∑ x, W x * g i x * g i x := by
    rw [diag, show (s i)^2 / ν = s i * (s i / ν) from by ring]
    calc
      _ = (∑ x, W x * d i x * f x) * (s i / ν) := by
        rw [sum_mul]
        exact sum_congr rfl fun x _ => by unfold g; ring
      _ = _ := by rw [show ∑ x, W x * d i x * f x = s i from defn i]
  have h := ExposedFibreSquares.bessel univ univ W f g (fun x _ => nn x.1)
    (fun i _ => hit i) (fun i _ j _ ne => by rw [gram, off i j (Ne.symm ne), zero_mul])
  simp_rw [diag] at h
  rw [← sum_div] at h
  rw [mul_comm ν]
  exact (div_le_iff₀ pos).mp h

/-- Uniform bins, one missing symbol padded to a unique omission per seed.
Apply on candidates hitting every proposed list. -/
theorem omitted (s : Y → ℝ) (m : ℝ) (mp : 0 < m)
    (hit : ∀ i, 1 / m ≤ s i)
    (energy : ∑ i, (s i)^2 ≤ (1 - 1 / m) * ((m-1)/m)) :
    (Fintype.card Y : ℝ) ≤ (m-1)^2 := by
  have h := sum_le_sum (s := univ) fun i _ =>
    pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 / m) (hit i) 2
  replace h := h.trans energy
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  field_simp at h
  rw [← pow_two m, ← pow_two] at h
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < m^2)).mp h

#print axioms oneBin
#print axioms scores
#print axioms omitted
end ExposedProgramScores
