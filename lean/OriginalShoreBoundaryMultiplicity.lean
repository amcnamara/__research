import Std.Tactic

/-! Coefficients through cost three for two-rail cubic ladders.
An original edge contributes energy-budget units 1 at 00 and 2 at 11.
Its interior ground multiplicity divided by three is 2 at 00 and 3 at 11. -/
namespace OriginalShoreBoundaryMultiplicity

inductive State | left | right | empty | full deriving DecidableEq
open State

def edge : Bool → Bool → Nat × Nat
  | false,false => (1,2)
  | true,true => (2,3)
  | _,_ => (0,1)

def sites : State → Bool × Bool
  | left => (true,false)
  | right => (false,true)
  | empty => (false,false)
  | full => (true,true)

-- The physical top/bottom coordinates of a fixed shore swap on successive rungs.
def move (s t : State) : Nat × Nat :=
  let a := sites s
  let b := sites t
  let x := edge a.1 b.2
  let y := edge a.2 b.1
  let z := edge b.1 b.2
  (x.1+y.1+z.1,x.2*y.2*z.2)

structure Poly where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  deriving DecidableEq

def add (a b : Poly) : Poly := ⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2,a.c3+b.c3⟩
def zero : Poly := ⟨0,0,0,0⟩

def shift (k w : Nat) (p : Poly) : Poly :=
  match k with
  | 0 => ⟨w*p.c0,w*p.c1,w*p.c2,w*p.c3⟩
  | 1 => ⟨0,w*p.c0,w*p.c1,w*p.c2⟩
  | 2 => ⟨0,0,w*p.c0,w*p.c1⟩
  | 3 => ⟨0,0,0,w*p.c0⟩
  | _ => zero

def extend (v : State → Poly) (t : State) : Poly :=
  let term := fun s => shift (move s t).1 (move s t).2 (v s)
  add (term left) (add (term right) (add (term empty) (term full)))

def start : State → Poly | left => ⟨1,0,0,0⟩ | _ => zero
def run : Nat → State → Poly
  | 0 => start
  | n+1 => extend (run n)

def expected (t : Nat) : State → Poly
  | left => ⟨1,0,0,8*t⟩
  | right => ⟨0,0,0,6*(t+1)+8*t⟩
  | empty => ⟨0,0,4,0⟩
  | full => zero

theorem exact_transfer (t : Nat) : run (t+1) = expected t := by
  induction t with
  | zero => funext s; cases s <;> decide
  | succ t ih =>
    change extend (run (t+1)) = expected (t+1)
    rw [ih]
    funext s
    cases s <;> simp [extend,expected,shift,move,sites,edge,add,zero,Nat.mul_add] <;> omega

theorem opposite_mass (t : Nat) :
    (run (t+1) right).c3 = 6*(t+1)+8*t := by rw [exact_transfer]; rfl

#print axioms exact_transfer
#print axioms opposite_mass
end OriginalShoreBoundaryMultiplicity
