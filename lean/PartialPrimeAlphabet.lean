import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Three sparse slices of an unlabelled additive table determine the middle digit. -/
namespace PartialPrimeAlphabet
variable {p : ℕ} [Fact p.Prime]

theorem invariant {s : ZMod p} (hs : s ≠ 0) (f : ZMod p → ZMod p)
    (h : ∀ t, f (t + s) = f t) (t : ZMod p) : f t = f 0 := by
  have walk (n : ℕ) : f (n * s) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih]
  simpa only [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hs] using walk (t / s).val

theorem difference (g : ZMod p → ZMod p) {s : ZMod p} (hs : s ≠ 0)
    (c : ZMod p) (h : ∀ t, g (t+s) - g t = c) (t : ZMod p) :
    g t = c / s * t + g 0 := by
  have step (z : ZMod p) : g (z+s) - c / s * (z+s) = g z - c / s * z := by
    rw [mul_add, div_mul_cancel₀ _ hs]
    linear_combination h z
  have q := invariant hs (fun u => g u - c / s * u) step t
  rw [mul_zero, sub_zero] at q
  exact (sub_eq_iff_eq_add').mp q

theorem two_slices (f g h : ZMod p → ZMod p) {s : ZMod p} (hs : s ≠ 0)
    (base : ∀ t, f t + g t + h (2*t) = 0)
    (shift : ∀ t, f t + g (t+2*s) + h (2*t+2*s) = 0) :
    ∃ c, ∀ t, g t + g (t+s) + h (2*t) = c := by
  let w (t : ZMod p) := g t + g (t+s) + h (2*t)
  refine ⟨w 0, invariant hs w ?_⟩
  intro t
  unfold w
  rw [show t+s+s = t+2*s by ring, mul_add]
  linear_combination shift t - base t

theorem affine_digit (f g h : ZMod p → ZMod p) {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b)
    (base : ∀ t, f t + g t + h (2*t) = 0)
    (sa : ∀ t, f t + g (t+2*a) + h (2*t+2*a) = 0)
    (sb : ∀ t, f t + g (t+2*b) + h (2*t+2*b) = 0) :
    ∃ m, ∀ t, g t = m*t + g 0 := by
  obtain ⟨u, hu⟩ := two_slices f g h ha base sa
  obtain ⟨v, hv⟩ := two_slices f g h hb base sb
  refine ⟨(u-v)/(a-b), difference g (sub_ne_zero.mpr hne) _ ?_⟩
  intro t
  have e := hu (t-b)
  have d := hv (t-b)
  rw [sub_add_cancel] at d
  rw [show t-b+a = t+(a-b) by ring] at e
  linear_combination e - d

#print axioms affine_digit
end PartialPrimeAlphabet
