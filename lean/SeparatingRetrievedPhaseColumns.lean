import ProjectedTwoPhaseFourierMass

/-! Exact recovery of a Fourier column isolated by a supplied separating probe cube. -/
namespace SeparatingRetrievedPhaseColumns
open ShortParity AffineProjection ProjectedPhaseMass Classical

theorem restricted_coefficient (f : Mask n → Int) (obs : Mask n → Mask j)
    (lift : Mask j → Mask n) (adj : ∀ k x, dot (lift k) x = dot k (obs x)) (z : Mask j) :
    walsh (fun k => walsh f (lift k)) z = projected f obs z * volume j := by
  have h : (fun k => walsh f (lift k)) = walsh (projected f obs) := by
    funext k
    rw [projected_walsh]
    simp only [walsh,adj]
  rw [h, walsh_twice]

/-- Other supported columns can alias each other; only the requested coordinate must be isolated. -/
theorem isolated_coefficient (f : Mask n → Int) (obs : Mask n → Mask j)
    (lift : Mask j → Mask n) (adj : ∀ k x, dot (lift k) x = dot k (obs x)) (u : Mask n)
    (isolated : ∀ x, x ≠ u → obs x = obs u → f x = 0) :
    walsh (fun k => walsh f (lift k)) (obs u) = f u * volume j := by
  rw [restricted_coefficient f obs lift adj]
  congr 1
  unfold projected
  rw [← cube_spike u f]
  congr 1
  funext x
  by_cases eq : x = u
  · simp [eq]
  · by_cases alias : obs x = obs u
    · simp [eq,alias,isolated x eq alias]
    · simp [eq,alias]

#print axioms isolated_coefficient
end SeparatingRetrievedPhaseColumns
