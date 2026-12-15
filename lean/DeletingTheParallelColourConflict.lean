import AffineSubstitutionInPolynomialCalculus
import Mathlib.Tactic.Ring

namespace ParallelColourConflict
open MvPolynomial FormalAffinePC

variable {σ K : Type} [Field K] {S : Set (MvPolynomial σ K)}
local notation "Aff" => Submodule.span K (insert (1 : MvPolynomial σ K) (Set.range X))

private theorem negLine {p : MvPolynomial σ K} (hp : Der S 2 p) : Der S 2 (-p) := by
  simpa using hp.scale (-1 : K)

/-- One of the two nonzero local colours. Only remote is from the other vertex. -/
theorem erase
{p q r b c d : MvPolynomial σ K}
(aff : p ∈ Submodule.span K (insert 1 (Set.range X)))
(bd1 : (b+c+d-1).totalDegree ≤ 1) (bd2 : (r+q+d-1).totalDegree ≤ 1)
(top : Der S 2 (b+c+d-1))
(rest : Der S 2 (r+q+d-1))
(own : Der S 2 (p*r))
(same : Der S 2 (p*c))
(remote : Der S 2 (p*q)) : Der S 2 (p*b) := by
  have L : (b+c+d-1).totalDegree ≤ 1 := by
    exact bd1
  have R : (r+q+d-1).totalDegree ≤ 1 := by
    exact bd2
  have h := Der.add (Der.add (top.byAffine (by omega) aff)
    (negLine (rest.byAffine (by omega) aff))) (Der.add (Der.add own remote) (negLine same))
  rw [show (b+c+d-1)*p + -((r+q+d-1)*p) + (p*r+p*q + -(p*c)) = p*b by ring] at h
  exact h

theorem sumOut {p q r b : MvPolynomial σ K}
    (aff : b ∈ Aff) (bound : (p+q+r-1).totalDegree ≤ 1)
    (s : Der S 2 (p+q+r-1)) (hp : Der S 2 (p*b))
    (hq : Der S 2 (q*b)) (hr : Der S 2 (r*b)) : Der S 2 b := by
  have h := Der.add (Der.add (Der.add hp hq) hr) (negLine (s.byAffine (by omega) aff))
  rw [show p*b + q*b + r*b + -((p+q+r-1)*b) = b by ring] at h
  exact h

def proper (a b c : Fin 3) : Prop := a ≠ b ∧ b ≠ c ∧ c ≠ a
instance (a b c : Fin 3) : Decidable (proper a b c) := by unfold proper; infer_instance

/-- The two outside colours have separate domains. Each allowed pair lifts uniquely. -/
theorem rectangle : ∀ b c p q : Fin 3,
    (proper p q b ∧ proper p (2*q) c) ↔
      (b ≠ 0 ∧ c ≠ 0 ∧ p = b+c ∧ q = b+2*c) := by decide

#print axioms erase
#print axioms sumOut
#print axioms rectangle
end ParallelColourConflict
