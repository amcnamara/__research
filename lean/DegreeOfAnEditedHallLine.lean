import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.SetTheory.Cardinal.Order

namespace EditedHallLine

open MvPolynomial MonomialOrder

/-- Pass to a degree-compatible term order, using arbitrary variable names. -/
theorem degreeProduct {σ R : Type*} [CommRing R] [IsDomain R]
    (E D : MvPolynomial σ R) (he : E ≠ 0) (hd : D ≠ 0) :
    (E * D).totalDegree = E.totalDegree + D.totalDegree := by
  obtain ⟨ord, hw⟩ := exists_wellOrder σ
  letI : LinearOrder σ := ord.swap
  letI : WellFoundedGT σ := hw
  rw [← degree_degLexDegree, degLex.degree_mul he hd,
      Finsupp.degree_add, degree_degLexDegree, degree_degLexDegree]

/-- The caller has set the cap after reserving a specific upstream multiplier. -/
theorem changedParent {σ R : Type*} [CommRing R] [IsDomain R]
    (P E D : MvPolynomial σ R) (d : ℕ)
    (old : P.totalDegree ≤ d) (ne : D ≠ 0) :
    (P + E * D).totalDegree ≤ d ↔ E = 0 ∨ E.totalDegree + D.totalDegree ≤ d := by
  have edit : (P + E * D).totalDegree ≤ d ↔ (E * D).totalDegree ≤ d := by
    constructor
    · intro h
      have a := (totalDegree_sub (P + E * D) P).trans (max_le h old)
      simpa using a
    · exact fun h => (totalDegree_add _ _).trans (max_le old h)
  rw [edit]
  by_cases h : E = 0
  · simp [h]
  · rw [degreeProduct E D h ne, or_iff_right h]

#print axioms degreeProduct
#print axioms changedParent
end EditedHallLine
