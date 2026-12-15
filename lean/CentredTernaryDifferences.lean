import Std

namespace CentredTernaryDifferences

abbrev F := Fin 3

def weight (x : F) : Nat := if x == 0 then 0 else 1

def legal (a b c d : F) : Prop :=
  a+b = c+d ∧ (a=b ∨ c=d)

set_option maxHeartbeats 3000000

-- Rotations within each pair, and exchange of the two pairs, allow this
-- normal form for any entered port.
theorem forced : ∀ a b c d : F, a ≠ 0 →
    (legal a b c d ∧ weight a + weight b + weight c + weight d ≤ 2 ↔
       b=0-a ∧ c=0 ∧ d=0) := by
  unfold legal
  decide

theorem norm : ∀ m d h : F,
   (m+d)*(m+d) + (m-d)*(m-d) - ((m+h)*(m+h)+(m-h)*(m-h)) =
     2*(d*d-h*h) := by decide

-- The constant layer of the transfer from outgoing to incoming
-- half-differences. Sheet order is 0,1,2 on A, then 0,1,2 on B.
def transfer : Fin 6 → Fin 6 → F :=
  let rows : Array (Array F) :=
    #[#[2,1,2,0,0,2], #[2,2,1,2,0,0], #[1,2,2,0,2,0],
      #[1,0,1,2,1,2], #[1,1,0,2,2,1], #[0,1,1,1,2,2]]
  fun i j => (rows[i.val]!).getD j.val 0

theorem first : ∀ i, transfer i i ≠ 0 := by decide

theorem second : ∀ i j, i ≠ j →
   transfer i i * transfer j j ≠ transfer i j * transfer j i := by decide

#print axioms forced
#print axioms norm
#print axioms first
#print axioms second

end CentredTernaryDifferences
