import HiddenColorParityQueries

/-! The live signed count is doubled to clear the one-bit condition.
    The uniform signed count is then subtracted. The same calculation
    applies on the queried coordinates after a Fourier translation. -/
namespace QuadraticColorSign

open ShortParity AffineProjection HiddenColorParityQueries Classical

def excess (U : Mask n → Mask n) (a b : Mask n) (d : Bool) : Int :=
  cube fun v => cube fun u =>
    let z := spin (dot (U v) u)
    let bit := dot a u ^^ dot b v
    (if bit = d then 2*z else 0) - z

private theorem center (x d : Bool) (z : Int) :
    (if x = d then 2*z else 0) - z = z * spin x * spin d := by
  cases x <;> cases d <;> simp [spin] <;> omega

private theorem flat (a : Mask n) (ha : a ≠ emptyMask) :
    cube (fun x => spin (dot a x)) = 0 := by
  have h := mean a ha false
  rw [show density a false = _ from funext (expanded a false)] at h
  rw [cube_add, volume, cube_scale] at h
  simp only [show spin false = 1 by rfl, Int.mul_one] at h
  omega

/-- U is the inverse of the desired dual map A. -/
theorem one (U A : Mask n → Mask n) (inv : ∀ v a, U v = a ↔ v = A a)
    (a b : Mask n) (d : Bool) :
    excess U a b d = (2^n) * spin (dot b (A a)) * spin d := by
  classical
  unfold excess
  have term (u v : Mask n) :
      (if (dot a u ^^ dot b v) = d then 2 * spin (dot (U v) u) else 0) -
        spin (dot (U v) u) =
      spin (dot (sx (U v) a) u) * spin (dot b v) * spin d := by
    rw [center, dot_sx, spin_xor, spin_xor]
    ac_rfl
  simp only [term, cube_scale]
  rw [← cube_spike (A a) (fun v => 2^n * spin (dot b v))]
  congr 2
  funext v
  by_cases h : v = A a
  · rw [if_pos h, (inv v a).mpr h, sx_self]
    simp only [dot_empty, spin, Bool.false_eq_true, if_false]
    rw [volume]
  · rw [if_neg h, flat (sx (U v) a) (fun e => h ((inv v a).mp (eq_of_sx_empty e)))]
    exact Int.zero_mul _

private theorem cancel (x y d : Bool) (r : Int) :
    (r * spin x * spin d) * (r * spin y * spin d) * (r * spin (x ^^ y) * spin d)
        = r*r*r * spin d := by
  cases x <;> cases y <;> cases d <;>
    simp [spin, Int.mul_neg, Int.neg_mul]

theorem three (U V W A B : Mask n → Mask n)
    (hU : ∀ v a, U v = a ↔ v = A a) (hV : ∀ v a, V v = a ↔ v = B a)
    (hW : ∀ v a, W v = a ↔ v = sx (A a) (B a))
    (a b : Mask n) (d : Bool) :
    excess U a b d * excess V a b d * excess W a b d = 2^n*2^n*2^n*spin d := by
  rw [one U A hU, one V B hV, one W (fun x => sx (A x) (B x)) hW, dot_right]
  exact cancel _ _ _ _

#print axioms one
#print axioms three

end QuadraticColorSign
