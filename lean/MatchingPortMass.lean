import Std

namespace MatchingPortMass

def rows : List (List Nat) := [[0,1,2], [0,1,3], [2,3,4], [0,3,4], [1,2,4]]

def orders : List (List Nat) → List (List Nat)
  | [] => [[]]
  | row :: rest => (orders rest).flatMap fun used =>
      (row.filter fun j => !used.contains j).map fun j => j :: used

def edgeCounts : List (List Nat) :=
  (List.range 5).map fun i =>
    (rows[i]!).map fun j => ((orders rows).filter fun p => p[i]! == j).length

/-- The printed service graph's exact positive edge numerators and unweighted denominator. -/
theorem five_by_five :
    (orders rows).length = 13 ∧
    edgeCounts = [[4,5,4],[5,4,4],[4,4,5],[4,5,4],[4,5,4]] := by decide

/-- A relay gives two fillings when the first named permission is outside the matching. -/
theorem relay_mass :
    ((orders rows).map fun p => if p[0]! == 0 then 1 else 2).sum = 22 := by decide

/-- The rare old shore remains visible at 1/10000 if the total positive-gap mass is at most one.
    Multiplying by the arbitrary denominator accommodates a rational thermal mass. -/
theorem rare_shore (den tail : Nat) (positive : 0 < den) (cold : tail ≤ den) :
    (117+531441)*den+tail < (10000*117)*den := by omega

/-- Cooling one edge by a/b keeps every stratum's new scaled total between a and b
    times its old total. Used with the perfect stratum and each two-hole stratum. -/
theorem one_edge_cooling (a b unused used : Nat) (h : a ≤ b) :
    a*(unused+used) ≤ b*unused+a*used ∧ b*unused+a*used ≤ b*(unused+used) := by
  constructor
  · rw [Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right unused h) _
  · rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right used h) _

#print axioms five_by_five
#print axioms relay_mass
#print axioms rare_shore
#print axioms one_edge_cooling
end MatchingPortMass
