import TwoPhaseWalshRows
import DistantStarAffineMarginal

/-! The signed two-address formula for a projected Fourier probability, with exact integer scales. -/
namespace ProjectedPhaseMass
open ShortParity AffineProjection TwoPhaseRows Classical

def volume (n : Nat) : Int := cube (fun _ : Mask n => 1)

private theorem flat (x : Mask n) : walsh (fun _ : Mask n => 1) x =
    if x = emptyMask then volume n else 0 := by
  classical
  have unit : atom ([] : List (Mask n)) emptyMask = fun _ => 1 := by
    funext y
    simp [atom, Fits]
  simpa [unit, Spanned, volume, dot_comm x emptyMask, spin] using
    affine_fourier ([] : List (Mask n)) emptyMask x

theorem walsh_twice (f : Mask n → Int) (x : Mask n) :
    walsh (walsh f) x = f x * volume n := by
  classical
  have h := correlated_row f (fun _ => 1) x
  simp only [Int.mul_one, flat] at h
  rw [h, ← cube_spike x (fun z => f z * volume n)]
  congr 1
  funext y
  by_cases hy : y = x
  · simp [hy]
  · have hd : sx y x ≠ emptyMask := fun eq => hy (eq_of_sx_empty eq)
    simp [hd,hy]

def correlation (f : Mask n → Int) (h : Mask n) : Int :=
  cube (fun u => f u * f (sx u h))

theorem square_spectrum (f : Mask n → Int) (h : Mask n) :
    walsh (fun a => walsh f a * walsh f a) h = correlation f h * volume n := by
  rw [correlated_row, correlation, ←cube_scale]
  congr 1
  funext u
  rw [walsh_twice]
  ac_rfl

theorem projected_mass (f : Mask n → Int) (obs : Mask n → Mask j)
    (lift : Mask j → Mask n) (adj : ∀ k a, dot (lift k) a = dot k (obs a)) (z : Mask j) :
    projected (fun a => walsh f a * walsh f a) obs z * volume j =
      walsh (fun k => correlation f (lift k)) z * volume n := by
  let mass := projected (fun a => walsh f a * walsh f a) obs
  have component (k : Mask j) : walsh mass k = correlation f (lift k) * volume n := by
    unfold mass
    rw [projected_walsh]
    simp only [←adj]
    exact square_spectrum f (lift k)
  change mass z * volume j = _
  rw [←walsh_twice mass z]
  have eq : walsh mass = fun k => correlation f (lift k) * volume n := funext component
  rw [eq, walsh_scale]

#print axioms projected_mass
end ProjectedPhaseMass
