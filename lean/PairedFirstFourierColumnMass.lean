import FiniteAffineProjectionFourier

/-! Two forward first-sign queries at a common second index measure the actual column energy. -/
namespace PairedFirstFourierColumnMass
open ShortParity AffineProjection

theorem same_row_energy (G : Mask n → Mask m → Int) (u : Mask n) :
    cube (fun y => walsh (fun x => G x y) u * walsh (fun x => G x y) u) =
    cube (fun y => cube (fun x => cube (fun z => G x y * G z y * spin (dot u (sx x z))))) := by
  congr 1
  funext y
  unfold walsh
  rw [←cube_scale]
  congr 1
  funext x
  rw [Int.mul_comm, ←cube_scale]
  congr 1
  funext z
  rw [dot_comm u (sx x z), dot_sx, spin_xor, dot_comm x u, dot_comm z u]
  ac_rfl

#print axioms same_row_energy
end PairedFirstFourierColumnMass
