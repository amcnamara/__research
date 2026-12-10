import Std

namespace SquareHallBinaryCounter

def val (x : Bool) := if x then 1 else 0

theorem half_add (a b lo hi out : Bool)
    (sum : val a + val b = val lo + val hi)
    (remainder : val out + val lo = val hi) :
    val a + val b = val out + 2 * val lo := by omega

theorem half_bits (a b : Bool) :
    val a + val b = val (a && b) + val (a || b) ∧
    ((a && b) = true → (a || b) = true) ∧
    val (xor a b) + val (a && b) = val (a || b) := by
  cases a <;> cases b <;> decide

theorem full_add (a b c mid first out second carry : Nat)
    (one : a + b = mid + 2*first) (two : mid + c = out + 2*second)
    (join : first + second = carry) : a+b+c = out+2*carry := by omega

theorem carry_bits (a b c : Bool) :
    val (a && b) + val ((xor a b) && c) = val ((a && b) || ((xor a b) && c)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- A missing source edge rules out choosing both endpoint vertices. -/
theorem raw_cell (allowed left right : Bool) :
    (allowed = false → left = true → (!right) = true) ↔
    (left = true → right = true → allowed = true) := by
  cases allowed <;> cases left <;> cases right <;> decide

#print axioms half_add
#print axioms half_bits
#print axioms full_add
#print axioms carry_bits
#print axioms raw_cell
end SquareHallBinaryCounter
