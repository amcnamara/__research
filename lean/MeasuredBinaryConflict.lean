import AffineSubstitutionInPolynomialCalculus
import Mathlib.Tactic.Ring

namespace MeasuredBinaryConflict

open MvPolynomial FormalAffinePC

/-- Compose two forbidden pairs under one fixed guard. The bridge is the
sum of two named-triple relations, independently obtained by reduction. -/
theorem join
{σ K : Type} [Field K] {S : Set (MvPolynomial σ K)} {d : ℕ}
{G P Q R a c : MvPolynomial σ K}
(guard : G.totalDegree + 2 ≤ d)
(afP : P.totalDegree ≤ 1) (afQ : Q.totalDegree ≤ 1)
(afA : a ∈ Submodule.span K (insert 1 (Set.range X)))
(afC : c ∈ Submodule.span K (insert 1 (Set.range X)))
(left : FormalAffinePC.Der S d (G * P)) (right : FormalAffinePC.Der S d (G * Q))
(bridge : FormalAffinePC.Der S d (G * (P*c + Q*a - R))) :
FormalAffinePC.Der S d (G * R) := by
  have hp := (totalDegree_mul G P).trans (Nat.add_le_add_left afP G.totalDegree)
  have hq := (totalDegree_mul G Q).trans (Nat.add_le_add_left afQ G.totalDegree)
  have x := left.byAffine (by omega) afC
  have y := right.byAffine (by omega) afA
  have h := Der.add (Der.add x y) (bridge.scale (-1 : K))
  rw [neg_one_smul, show G*P*c + G*Q*a + -(G * (P*c + Q*a - R)) = G*R by ring] at h
  exact h

variable {σ K : Type} [Field K] {S : Set (MvPolynomial σ K)} {d : ℕ}

/-- Guard an already derived low-degree line. Only the *resulting* degree
of the line plus the number of factors consumes the multiplication budget. -/
theorem guardLine (L : List (MvPolynomial σ K))
    (aff : ∀ x ∈ L, x ∈ Submodule.span K (insert 1 (Set.range X)))
    {p : MvPolynomial σ K} (hp : Der S d p) (b : p.totalDegree + L.length ≤ d) :
    Der S d (p * L.prod) := by
  induction L generalizing p with
  | nil => simpa using hp
  | cons x xs ih =>
    have hx := aff x (by simp)
    have he := (totalDegree_mul p x).trans (Nat.add_le_add_left (affineDegree hx) p.totalDegree)
    simp only [List.length_cons] at b
    rw [List.prod_cons, ← mul_assoc]
    exact ih (fun y hy => aff y (List.mem_cons_of_mem _ hy)) (hp.byAffine (by omega) hx)
      (by omega)

/-- The winning child's unit can be used after the rejected child's proof.
The surviving side need not itself have produced any certificate. -/
theorem retain {G newGuard bad : MvPolynomial σ K}
    (dead : Der S d newGuard)
    (rewriteGuard : Der S d (G*bad - newGuard)) : Der S d (G*bad) := by
  simpa using Der.add rewriteGuard dead

#print axioms join
#print axioms guardLine
#print axioms retain
end MeasuredBinaryConflict
