import PhysicalPnp.WarmPatchObservationsBound

/-! Ratios of two supported unnormalized patch-sector masses at fugacity three
quarters. A common reference for each sector controls both orientations of
the ratio between two signed physical instances. -/

namespace PhysicalPnp.WarmOutputSectors

open IsingPatchNetwork (Cable Patches)
open WarmPatchObservations (mass blind)

/-- The two weights may represent hard sector pins or public nonnegative reweightings. -/
def Supported (w : Patches N → ℚ) := (∀ a,0≤w a) ∧ ∃ a,0<w a

def ratio (neg : Cable N → Bool) (accept reject : Patches N → ℚ) : ℚ :=
  mass neg accept / mass neg reject

def referenceRatio (accept reject : Patches N → ℚ) : ℚ := blind accept / blind reject

def radius (N : ℕ) : ℚ := 1+(1/2:ℚ)^N

theorem radius_pos (N : ℕ) : 0 < radius N := by unfold radius; positivity

theorem ratio_pos (neg : Cable N → Bool) (accept reject : Patches N → ℚ)
    (a : Supported accept) (b : Supported reject) : 0 < ratio neg accept reject :=
  div_pos (WarmPatchObservations.mass_pos neg accept a.1 a.2) (WarmPatchObservations.mass_pos neg reject b.1 b.2)

private theorem quotient_bound {s x y u v : ℚ} (s0 : 0≤s) (y0 : 0<y) (u0 : 0≤u) (v0 : 0<v)
    (num : x≤s*u) (den : v≤s*y) : x/y ≤ s^2*(u/v) := by
  rw [← mul_div_assoc,div_le_div_iff₀ y0 v0]
  exact (mul_le_mul num den v0.le (mul_nonneg s0 u0)).trans_eq (by ring)

theorem against_reference (neg : Cable N → Bool) (hN : 0<N) (accept reject : Patches N → ℚ)
    (a : Supported accept) (b : Supported reject) :
    ratio neg accept reject ≤ (radius N)^2 * referenceRatio accept reject ∧
      referenceRatio accept reject ≤ (radius N)^2 * ratio neg accept reject := by
  have band : WarmPatchObservations.Band neg (radius N) := fun x => WarmCableBand.pointwise neg x hN
  have A := WarmPatchObservations.masses neg _ band accept a.1
  have B := WarmPatchObservations.masses neg _ band reject b.1
  have ma := WarmPatchObservations.mass_pos neg accept a.1 a.2
  have mb := WarmPatchObservations.mass_pos neg reject b.1 b.2
  have ba := WarmPatchObservations.blind_pos accept a.1 a.2
  have bb := WarmPatchObservations.blind_pos reject b.1 b.2
  have r := (radius_pos N).le
  exact ⟨quotient_bound r mb ba.le bb A.2 B.1,quotient_bound r bb ma.le mb A.1 B.2⟩

theorem comparison (hN : 0<N) (s t : Cable N → Bool) (accept reject : Patches N → ℚ)
    (a : Supported accept) (b : Supported reject) :
    ratio s accept reject ≤ (radius N)^4 * ratio t accept reject ∧
    ratio t accept reject ≤ (radius N)^4 * ratio s accept reject := by
  have one (u v : Cable N → Bool) := (against_reference u hN accept reject a b).1.trans
    (mul_le_mul_of_nonneg_left (against_reference v hN accept reject a b).2 (sq_nonneg (radius N)))
  exact ⟨(one s t).trans_eq (by ring),(one t s).trans_eq (by ring)⟩

/-- The reciprocal multiplicative gap relative to either positive denominator. -/
theorem relative_gap (hN : 0<N) (s t : Cable N → Bool) (accept reject : Patches N → ℚ)
    (a : Supported accept) (b : Supported reject) :
    |ratio s accept reject / ratio t accept reject - 1| ≤ (radius N)^4-1 := by
  have ht := ratio_pos t accept reject a b
  have hs := ratio_pos s accept reject a b
  have band := comparison hN s t accept reject a b
  have dim : 1 ≤ (radius N)^4 := one_le_pow₀ (by unfold radius; exact le_add_of_nonneg_right (by positivity))
  set x := ratio s accept reject/ratio t accept reject
  have x0 : 0<x := div_pos hs ht
  have upper : x≤(radius N)^4 := (div_le_iff₀ ht).mpr band.1
  have lower : 1≤(radius N)^4*x := by
    change 1≤(radius N)^4*(ratio s accept reject/ratio t accept reject)
    rw [← mul_div_assoc,le_div_iff₀ ht,one_mul]
    exact band.2
  apply abs_sub_le_iff.mpr
  constructor
  · linarith
  · by_cases side : 1≤x
    · linarith
    · nlinarith only [lower,mul_nonneg (sub_nonneg.mpr dim) (sub_nonneg.mpr (le_of_not_ge side))]

theorem radius_four (N : ℕ) : (radius N)^4 - 1 ≤ 15*(1/2:ℚ)^N := by
  let x := (1/2:ℚ)^N
  have pos : 0≤x := by dsimp [x]; positivity
  have upper : x≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : x*x≤x := mul_le_of_le_one_right pos upper
  have h3 : x^3≤x := (show x^3=x*x*x by ring).le.trans ((mul_le_mul_of_nonneg_right h2 pos).trans h2)
  have h4 : x^4≤x := (pow_succ x 3).le.trans ((mul_le_mul_of_nonneg_right h3 pos).trans h2)
  change (1+x)^4-1≤15*x
  nlinarith only [h2,h3,h4]

end PhysicalPnp.WarmOutputSectors
