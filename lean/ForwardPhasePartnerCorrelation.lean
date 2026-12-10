import ProjectedTwoPhaseFourierMass

/-! Cross correlations of two physical phase rows, with integer Walsh normalization. -/
namespace ForwardPhasePartner
open ShortParity AffineProjection TwoPhaseRows ProjectedPhaseMass

private theorem mul_cubes (f : Mask n → Int) (g : Mask k → Int) (h : Int) :
    cube f * cube g * h = cube (fun y => cube (fun z => f y * g z * h)) := by
  calc
    _ = cube (fun y => f y * (cube g * h)) := by rw [cube_scale]; ac_rfl
    _ = _ := by
      congr 1
      funext y
      calc
        _ = cube (fun z => g z * (f y * h)) := by rw [cube_scale]; ac_rfl
        _ = _ := by congr 1; funext z; ac_rfl

private theorem permute_sums (F : Mask n → Mask m → Mask k → Int) :
    cube (fun v => cube (fun y => cube (fun z => F v y z))) =
      cube (fun y => cube (fun z => cube (fun v => F v y z))) := by
  rw [cube_swap]
  congr 1
  funext y
  exact cube_swap _

/-- One product-row Walsh coefficient accounts for the displacement of two first rows. -/
theorem product_row (f g h k : Mask n → Int) (t : Mask n) :
    cube (fun v => walsh f v * walsh g (sx v t) * (h v * k (sx v t))) =
      cube (fun y => cube (fun z => f y * g z * spin (dot t z) *
        walsh (fun v => h v * k (sx v t)) (sx y z))) := by
  simp only [walsh, mul_cubes, dot_sx, spin_xor]
  rw [permute_sums]
  congr 1
  funext y
  congr 1
  funext z
  rw [Int.mul_comm (f y * g z * spin (dot t z)), ← cube_scale]
  congr 1
  funext v
  rw [dot_comm v y, dot_comm v z]
  ac_rfl

private theorem cross_spectrum (f g : Mask n → Int) (w : Mask n) :
    walsh (fun a => walsh f a * walsh g a) w =
      cube (fun u => f u * g (sx u w)) * volume n := by
  rw [correlated_row, ← cube_scale]
  simp only [walsh_twice, Int.mul_assoc]

private theorem walsh_cube (F : Mask m → Mask n → Int) (t : Mask n) :
    walsh (fun b => cube (fun u => F u b)) t = cube (fun u => walsh (F u) t) := by
  unfold walsh
  calc
    _ = cube (fun b => cube (fun u => F u b * spin (dot t b))) := by simp only [cube_scale]
    _ = _ := cube_swap _

/-- The measured two-register characteristic is a shifted pre-final correlation. -/
theorem joint_spectrum (F : Mask n → Mask m → Int) (w : Mask n) (t : Mask m) :
    walsh (fun b => walsh (fun a => walsh (fun u => walsh (F u) b) a *
      walsh (fun u => walsh (F u) b) a) w) t =
    cube (fun u => cube (fun v => F u v * F (sx u w) (sx v t))) * volume m * volume n := by
  simp only [cross_spectrum, walsh_scale, walsh_cube, cube_scale]

#print axioms product_row
#print axioms joint_spectrum
end ForwardPhasePartner
