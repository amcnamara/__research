import Std

namespace PrismIncidenceWeights

/-- Summing the private bit of two opposite exact-one contacts. -/
def fills : Bool × Bool → Nat
  | (false,false) => 2
  | (true,true) => 0
  | _ => 1

def source (e : Bool × Bool) : Nat :=
  (if e.1 then 2 else 1) * (if e.2 then 2 else 1)

def independent (e : Bool × Bool) : Bool := !(e.1 && e.2)

theorem one (e : Bool × Bool) :
    source e * fills e = if independent e then 2 else 0 := by
  rcases e with ⟨x,y⟩
  cases x <;> cases y <;> decide

def multiply : List Nat → Nat
  | [] => 1
  | x :: xs => x * multiply xs

/-- An incidence for every occurrence, including parallel pairs. -/
theorem all_contacts (edges : List (Bool × Bool)) :
    multiply (edges.map source) * multiply (edges.map fills) =
      if edges.all independent then 2^edges.length else 0 := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.map_cons, multiply, multiply,
        List.length_cons, List.all_cons]
    have r : source e * multiply (es.map source) * (fills e * multiply (es.map fills)) =
        source e * fills e * (multiply (es.map source) * multiply (es.map fills)) := by ac_rfl
    rw [r, one, ih, Nat.pow_succ]
    cases independent e <;> cases es.all independent <;> simp [Nat.mul_comm]

/-- The last two free names have XOR equal to the chosen signed bit.
    Either first-name value has exactly one possible partner. -/
theorem free_pair (spin gauge flip first second : Bool) :
    ((first ^^ second) ^^ (gauge ^^ flip) == spin ^^ gauge) =
       (second == first ^^ (spin ^^ flip)) := by
  cases spin <;> cases gauge <;> cases flip <;> cases first <;> cases second <;> decide

#print axioms one
#print axioms all_contacts
#print axioms free_pair

end PrismIncidenceWeights
