import FiniteAffineProjectionFourier

/-! The integer numerator of two successive signed rectangular Walsh transforms. -/
namespace TwoPhaseRows
open ShortParity AffineProjection

theorem correlated_row (h d : Mask n → Int) (b : Mask n) :
    walsh (fun v => walsh h v * d v) b =
      cube (fun y => h y * walsh d (sx y b)) := by
  unfold walsh
  calc
    cube (fun v => cube (fun y => h y * spin (dot v y)) * d v * spin (dot b v)) =
        cube (fun v => cube (fun y => h y * spin (dot v y) * (d v * spin (dot b v)))) := by
          congr 1
          funext v
          rw [cube_scale]
          ac_rfl
    _ = cube (fun y => cube (fun v => h y * spin (dot v y) * (d v * spin (dot b v)))) :=
          cube_swap _
    _ = _ := by
          congr 1
          funext y
          rw [Int.mul_comm (h y), ← cube_scale]
          congr 1
          funext v
          rw [dot_sx, spin_xor, dot_comm v y]
          ac_rfl

def firstTransform (G : Mask n → Mask m → Int) (u : Mask n) (v : Mask m) : Int :=
  walsh (fun y => walsh (fun x => G x y) u) v

def gateNumerator (G D : Mask n → Mask m → Int) (a : Mask n) (b : Mask m) : Int :=
  walsh (fun u => walsh (fun v => firstTransform G u v * D u v) b) a

theorem two_phase_rows (G D : Mask n → Mask m → Int) (a : Mask n) (b : Mask m) :
    gateNumerator G D a b =
      cube (fun u => cube (fun y =>
        walsh (fun x => G x y) u * walsh (D u) (sx y b)) * spin (dot a u)) := by
  unfold gateNumerator firstTransform
  simp only [correlated_row]
  rfl

#print axioms two_phase_rows
end TwoPhaseRows
