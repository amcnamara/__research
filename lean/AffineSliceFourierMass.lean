import ProjectedTwoPhaseFourierMass

/-! An average of squared Walsh coefficients on translated slices gives the full coset mass. -/
namespace AffineSliceFourierMass
open ShortParity AffineProjection ProjectedPhaseMass

def slice (f : Mask n → Int) (lift : Mask j → Mask n) (x : Mask n) (t : Mask j) :=
  f (sx x (lift t))

def energy (f : Mask n → Int) (lift : Mask j → Mask n) (z : Mask j) :=
  cube (fun x => walsh (slice f lift x) z * walsh (slice f lift x) z)

private theorem walsh_average (F : Mask n → Mask j → Int) (k : Mask j) :
    walsh (fun z => cube (fun x => F x z)) k = cube (fun x => walsh (F x) k) := by
  unfold walsh
  calc
    _ = cube (fun z => cube (fun x => F x z * spin (dot k z))) := by simp only [cube_scale]
    _ = _ := cube_swap _

private theorem slice_correlation (f : Mask n → Int) (lift : Mask j → Mask n)
    (add : ∀ s t, lift (sx s t) = sx (lift s) (lift t)) (k : Mask j) :
    cube (fun x => correlation (slice f lift x) k) = correlation f (lift k) * volume j := by
  unfold correlation slice
  rw [cube_swap]
  have per (t : Mask j) : cube (fun x => f (sx x (lift t)) * f (sx x (lift (sx t k)))) =
      cube (fun x => f x * f (sx x (lift k))) := by
    simp only [add, ← sx_assoc]
    exact cube_shift (fun x => f x * f (sx x (lift k))) (lift t)
  simp only [per]
  simpa [volume, Int.mul_comm] using
    cube_scale (fun _ : Mask j => (1 : Int)) (cube (fun x => f x * f (sx x (lift k))))

private theorem energy_spectrum (f : Mask n → Int) (lift : Mask j → Mask n)
    (add : ∀ s t, lift (sx s t) = sx (lift s) (lift t)) (k : Mask j) :
    walsh (energy f lift) k = correlation f (lift k) * volume j * volume j := by
  unfold energy
  rw [walsh_average]
  simp only [square_spectrum, cube_scale, slice_correlation f lift add]

/-- Both sides use integer Walsh sums. No rank or injectivity of either map is required. -/
theorem slice_mass (f : Mask n → Int) (obs : Mask n → Mask j) (lift : Mask j → Mask n)
    (add : ∀ s t, lift (sx s t) = sx (lift s) (lift t))
    (adj : ∀ k t, dot (lift k) t = dot k (obs t)) (z : Mask j) :
    energy f lift z * volume n =
      projected (fun t => walsh f t * walsh f t) obs z * volume j * volume j := by
  apply walsh_injective (fun z => energy f lift z * volume n)
    (fun z => projected (fun t => walsh f t * walsh f t) obs z * volume j * volume j) _ z
  intro k
  simp only [walsh_scale, energy_spectrum f lift add, projected_walsh, ← adj]
  change correlation f (lift k) * volume j * volume j * volume n =
    walsh (fun t => walsh f t * walsh f t) (lift k) * volume j * volume j
  rw [square_spectrum]
  ac_rfl

#print axioms slice_mass
end AffineSliceFourierMass
