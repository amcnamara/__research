import Std

namespace OneShiftedSquare

abbrev C := Fin 3

def ok (a b c : C) : Bool := a != b && a != c && b != c

def line (x y z t : C) : Bool :=
  z + t == x + y + 1 && (y == x + 1 || z == t + 1)

def witness (x y z t : C) : C × C × C × C :=
  let a := 2 * (z*z + t*t - x*x - y*y - 1)
  let b := 0-a-z
  let c := 0-(a+1)-x
  (a,b,c,0-t-c)

def proper (x y z t a b c d : C) : Bool :=
  ok x (a+1) c && ok y b d && ok z a b && ok t c d

set_option maxHeartbeats 2000000

theorem sufficient : ∀ x y z t : C, line x y z t = true →
    let (a,b,c,d) := witness x y z t
    proper x y z t a b c d = true := by decide

theorem forced : ∀ x a b : C, ok x a b = true → x = 0-a-b := by decide

theorem necessary : ∀ a b c d : C,
    let x := 0-(a+1)-c
    let y := 0-b-d
    let z := 0-a-b
    let t := 0-c-d
    proper x y z t a b c d = true →
    line x y z t = true ∧ witness x y z t = (a,b,c,d) := by decide

theorem boundary (u edges cut first other dim : Nat)
    (a : 4 * first ≤ cut) (b : 4 * other ≤ cut)
    (e : 2 * edges + cut = 4 * u)
    (d : dim + u ≤ edges + first + other) : dim ≤ u := by omega

#print axioms sufficient
#print axioms forced
#print axioms necessary
#print axioms boundary

end OneShiftedSquare
