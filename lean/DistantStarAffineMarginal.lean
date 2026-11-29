import FiniteAffineProjectionFourier

/-! Equality of the normalized visible laws of two feasible binary affine systems
is equivalent to equality of the two visible row spaces, for a common base word. -/
namespace AffineProjection
open ShortParity Classical

def Fits (rows : List (Mask n)) (base x : Mask n) := ∀ p ∈ rows, dot p x = dot p base
noncomputable def atom (rows : List (Mask n)) (base x : Mask n) : Int :=
  if Fits rows base x then 1 else 0

theorem normalizer_pos (rows : List (Mask n)) (base : Mask n) : 0 < cube (atom rows base) := by
  have self : Fits rows base base := fun _ _ => rfl
  have lo := atom_le_cube (atom rows base) (fun x => by unfold atom; split <;> decide) base
  simpa [atom, self] using lo

private theorem shifted_atom (rows : List (Mask n)) (base x h : Mask n) (k : Kills rows h) :
    atom rows base (sx x h) = atom rows base x := by
  have iff : Fits rows base (sx x h) ↔ Fits rows base x := by
    constructor <;> intro fit p hp
    · simpa [dot_right, k p hp] using fit p hp
    · simpa [dot_right, k p hp] using fit p hp
  simp [atom, iff]

private theorem forced (span : Spanned rows a) (fit : Fits rows base x) :
    dot a x = dot a base := by
  have k : Kills rows (sx x base) := by intro p hp; simp [dot_right,fit p hp]
  have eq := span_killed span k
  cases hx : dot a x <;> cases hb : dot a base <;> simp_all [dot_right]

theorem affine_fourier (rows : List (Mask n)) (base a : Mask n) :
    walsh (atom rows base) a =
      if Spanned rows a then cube (atom rows base)*spin (dot a base) else 0 := by
  by_cases span : Spanned rows a
  · rw [if_pos span, ←cube_scale]; unfold walsh
    congr 1; funext x
    by_cases fit : Fits rows base x
    · rw [forced span fit]
    · simp [atom,fit]
  · rw [if_neg span]; unfold walsh
    obtain ⟨h,k,flip⟩ := separation span
    let f := fun x => atom rows base x * spin (dot a x)
    have flipAll : (fun x => f (sx x h)) = (fun x => f x * -1) := by
      funext x; cases e : dot a x <;>
        simp [f, shifted_atom rows base x h k, dot_right, flip, e, spin]
    have cancel := cube_shift f h
    rw [flipAll, cube_scale] at cancel
    change cube f = 0; omega

noncomputable def projected (f : Mask n → Int) (obs : Mask n → Mask v) (z : Mask v) : Int :=
  cube (fun x => if obs x = z then f x else 0)

theorem projected_walsh (f : Mask n → Int) (obs : Mask n → Mask v) (a : Mask v) :
    walsh (projected f obs) a = cube (fun x => f x * spin (dot a (obs x))) := by
  unfold walsh projected
  calc
    _ = cube (fun y => cube (fun x => (if obs x = y then f x else 0) * spin (dot a y))) := by
      congr 1; funext y; rw [cube_scale]
    _ = _ := by
      rw [cube_swap]; congr 1; funext x
      calc
        _ = cube (fun y => if y = obs x then f x * spin (dot a y) else 0) := by
          congr 1; funext y; by_cases eq : y=obs x <;> simp [eq, Ne.symm]
        _ = _ := cube_spike _ _

theorem observed_spectrum (rows : List (Mask n)) (base : Mask n)
    (obs : Mask n → Mask v) (lift : Mask v → Mask n)
    (adj : ∀ a x, dot (lift a) x = dot a (obs x)) (a : Mask v) :
    walsh (projected (atom rows base) obs) a =
      if Spanned rows (lift a) then cube (atom rows base)*spin (dot a (obs base)) else 0 := by
  rw [projected_walsh]
  simpa [walsh,adj] using affine_fourier rows base (lift a)

private theorem signed_nonzero (x y : Int) (pos : 0 < x*y) (bit : Bool) :
    x*spin bit*y ≠ 0 := by
  intro zero; cases bit <;> simp [spin, Int.neg_mul] at zero <;> omega

/-- Equality is on all integer atom counts divided by their respective positive
normalizers. Both affine right sides are fixed by feasible base words. -/
theorem normalized_iff_duals (rows : List (Mask n)) (other : List (Mask m))
    (base : Mask n) (b : Mask m) (obs : Mask n → Mask v) (read : Mask m → Mask v)
    (lift : Mask v → Mask n) (embed : Mask v → Mask m)
    (adj : ∀ a x, dot (lift a) x = dot a (obs x))
    (adj' : ∀ a x, dot (embed a) x = dot a (read x)) (common : obs base = read b) :
    (∀ z, projected (atom rows base) obs z * cube (atom other b) =
      projected (atom other b) read z * cube (atom rows base)) ↔
    (∀ a, Spanned rows (lift a) ↔ Spanned other (embed a)) := by
  have pos := Int.mul_pos (normalizer_pos rows base) (normalizer_pos other b)
  have pos' := Int.mul_pos (normalizer_pos other b) (normalizer_pos rows base)
  constructor
  · intro eq a
    have transformed := congrArg (fun f => walsh f a) (funext eq)
    simp only [walsh_scale, observed_spectrum rows base obs lift adj,
      observed_spectrum other b read embed adj', common] at transformed
    constructor
    · intro l; apply Classical.byContradiction; intro r
      rw [if_pos l,if_neg r,Int.zero_mul] at transformed
      exact signed_nonzero _ _ pos _ transformed
    · intro r; apply Classical.byContradiction; intro l
      rw [if_neg l,if_pos r,Int.zero_mul] at transformed
      exact signed_nonzero _ _ pos' _ transformed.symm
  · intro same
    apply walsh_injective
    intro a
    rw [walsh_scale,walsh_scale,observed_spectrum rows base obs lift adj,
      observed_spectrum other b read embed adj', common]
    by_cases l : Spanned rows (lift a)
    · rw [if_pos l,if_pos ((same a).mp l)]; ac_rfl
    · have r : ¬Spanned other (embed a) := fun h => l ((same a).mpr h)
      simp [l,r]

#print axioms affine_fourier
#print axioms normalized_iff_duals
end AffineProjection
