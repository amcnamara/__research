import Std.Tactic

namespace FourValuedSignedStar

/-- Centering three doubled weights subtracts three. Both saturation
patterns give the same signed residue on the actual row. -/
theorem tightRow (w : Int) (tight : w = 2 ∨ w = 6) :
    (w-3) % 4 = 3 := by
  rcases tight with h | h <;> subst w <;> decide

/-- A positive and a negative pivot occurrence use the same centered
coordinate p. Their contributions cancel across any balanced bank list. -/
theorem bankSum (p : Int) (rows : List (Int × Int))
    (tight : ∀ ab ∈ rows, (p+ab.1)%4 = 3 ∧ (-p+ab.2)%4 = 3) :
    (rows.map (fun ab => ab.1+ab.2)).sum % 4 = (6*(rows.length : Int))%4 := by
  induction rows with
  | nil => decide
  | cons pair tail ih =>
    have h := tight pair (by simp)
    have t := ih (fun ab hab => tight ab (by simp [hab]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ]
    omega

theorem thirtyRows (p : Int) (rows : List (Int × Int)) (n : rows.length = 15)
    (tight : ∀ ab ∈ rows, (p+ab.1)%4 = 3 ∧ (-p+ab.2)%4 = 3) :
    (rows.map (fun ab => ab.1+ab.2)).sum % 4 = 2 := by
  rw [bankSum p rows tight,n]
  decide

end FourValuedSignedStar
