import Std

namespace PositiveVacanciesAfterNamedReadings

variable {V : Type} [DecidableEq V]

def put (v : V) (b : Bool) (rest : V → Bool) (x : V) : Bool :=
  if x = v then b else rest x

def independent (edges : List (V × V)) (word : V → Bool) : Bool :=
  edges.all fun e => !(word e.1 && word e.2)

def agrees (pins : List (V × Bool)) (word : V → Bool) : Bool :=
  pins.all fun pin => word pin.1 == pin.2

/-- Erasing one occupied vertex preserves independence on the actual edge roster. -/
theorem erase_independent (edges : List (V × V)) (v : V) (w : V → Bool)
    (h : independent edges (put v true w) = true) :
    independent edges (put v false w) = true := by
  unfold independent at *
  rw [List.all_eq_true] at *
  intro e he
  by_cases hl : e.1 = v
  · simp [put, hl]
  by_cases hr : e.2 = v
  · simp [put, hr]
  simpa [put, hl, hr] using h e he

/-- Previous readings may include either sign at any vertex other than the next one. -/
theorem erase_agrees (pins : List (V × Bool)) (v : V) (w : V → Bool)
    (fresh : ∀ p ∈ pins, p.1 ≠ v) (h : agrees pins (put v true w) = true) :
    agrees pins (put v false w) = true := by
  unfold agrees at *
  rw [List.all_eq_true] at *
  intro p hp
  simpa [put, fresh p hp] using h p hp

def accepted (edges : List (V × V)) (pins : List (V × Bool)) (v : V)
    (b : Bool) (w : V → Bool) : Bool :=
  independent edges (put v b w) && agrees pins (put v b w)

/-- Counts still favor vacancy after arbitrary admissible distinct named readings.
The residual list may be any common multiset for the two choices of the distinguished bit. -/
theorem conditional_vacancy_count (edges : List (V × V)) (pins : List (V × Bool))
    (v : V) (fresh : ∀ p ∈ pins, p.1 ≠ v) (rest : List (V → Bool)) :
    (rest.filter (accepted edges pins v true)).length ≤
    (rest.filter (accepted edges pins v false)).length := by
  induction rest with
  | nil => simp
  | cons w ws ih =>
    by_cases h : accepted edges pins v true w = true
    · have both := Bool.and_eq_true_iff.mp h
      have hv : accepted edges pins v false w = true := Bool.and_eq_true_iff.mpr
        ⟨erase_independent edges v w both.1, erase_agrees pins v w fresh both.2⟩
      simpa [List.filter_cons, h, hv] using ih
    · cases hv : accepted edges pins v false w <;> simp [List.filter_cons, h, hv] <;> omega

/-- Exact boundary for an independent third vote of bias n/d in the physical two-star comparison. -/
theorem calibration_boundary (n d : Int) :
    2*(3007*d-1984*n)>4225*d ↔ 3968*n<1789*d := by omega

/-- If the feasible upper mean stays below one by twice the possible TV movement, midpoint rounding
has error at most a quarter. All masses are scaled by one common positive denominator. -/
theorem midpoint_with_slack (den upper realMean observed err : Int)
    (lower : den ≤ 2*realMean) (hi : realMean ≤ upper)
    (slack : upper + 2*err ≤ den)
    (errorLo : realMean-err ≤ observed) (errorHi : observed ≤ realMean+err) :
    -den ≤ 4*observed-(den+2*upper) ∧ 4*observed-(den+2*upper) ≤ den := by omega

#print axioms erase_independent
#print axioms erase_agrees
#print axioms conditional_vacancy_count
#print axioms calibration_boundary
#print axioms midpoint_with_slack
end PositiveVacanciesAfterNamedReadings
