import Std.Tactic

namespace HallCliqueDiagonalCertificate

def bit : Bool → Nat
  | true => 1
  | false => 0

def occupied (pairs : List (Bool × Bool)) : Nat :=
  (pairs.map fun p => bit p.1 + bit p.2).sum

theorem one_per_pair {pairs : List (Bool × Bool)}
    (avoid : (true,true) ∉ pairs) : occupied pairs ≤ pairs.length := by
  induction pairs with
  | nil => simp [occupied]
  | cons p ps ih =>
    have rest := ih (fun h => avoid (List.mem_cons_of_mem _ h))
    have no : p ≠ (true,true) := fun h => avoid (by simp [h])
    rcases p with ⟨a,b⟩
    have localBound : bit a + bit b ≤ 1 := by
      cases a <;> cases b <;> simp_all [bit]
    change bit a + bit b + occupied ps ≤ ps.length+1
    omega

theorem hit {pairs : List (Bool × Bool)} (extra : pairs.length < occupied pairs) :
    (true,true) ∈ pairs := by
  by_cases present : (true,true) ∈ pairs
  · exact present
  · have h := one_per_pair present
    omega

#print axioms hit
end HallCliqueDiagonalCertificate
