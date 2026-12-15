import Std

namespace CyclicTernaryStrip

abbrev F := Fin 3
abbrev State := F × F
def trits : List F := [0, 1, 2]
def states : List State := trits.flatMap fun x => trits.map fun y => (x,y)

def cell (x p X b : F) : Bool :=
  (x+p == X+b) && (x == p || X == b)

theorem eliminate : ∀ x p X b : F, cell x p X b = true → b = x+p-X := by decide

theorem flux : ∀ x y X Y b p q : F, cell x p X b = true → cell y b Y q = true →
  X+Y = x+y+p-q := by decide

-- In this table the lower and upper prescribed values are both zero.
-- Entries are the bottom and top horizontal shifts and the vertical shift.
abbrev Column := F × F × F
def nextStates (o : Column) (r : State) : List State :=
  let (u,v,d) := o
  let (x,y) := r
  trits.filterMap fun X =>
    let b := x+u-X
    let Y := y+v+(b+d)
    if cell (x+u) 0 X b && cell (y+v) (b+d) Y 0 then some (X,Y) else none

def paths (s : State) (ops : List Column) : List State :=
  ops.foldl (fun a c => a.flatMap (nextStates c)) [s]

def M : Column := (1,2,0)
def W : List Column := [M,(0,0,0),(0,0,0),M]
def Z : List Column := [M,(0,0,2),(0,0,1),M]

def outcome (ops : List Column) : List (State × State) :=
  states.flatMap fun s => (states.filter fun t => (paths s ops).contains t).map fun t => (s,t)

set_option maxHeartbeats 6000000

theorem zero : outcome W =
    [((0,0),(0,0)),((1,2),(1,2)),((2,1),(2,1))] := by decide

theorem two : outcome Z =
    [((0,2),(1,1)),((0,2),(2,0)),((2,0),(1,1)),((2,0),(2,0))] := by decide

theorem period : outcome [M,M,M,M] = outcome [M,M] := by decide

-- Free upper departures next to the second pair. The incoming lower
-- boundary and the last upper departure stay zero.
def trial (q : F) (o : Column) (r : State) : List State :=
  let (u,v,d) := o
  let (x,y) := r
  trits.filterMap fun X =>
    let b := x+u-X
    let Y := y+v+(b+d)-q
    if cell (x+u) 0 X b && cell (y+v) (b+d) Y q then some (X,Y) else none

def three (x y : F) (a b : Column) : List State :=
  ((states.flatMap (trial x M)).flatMap (trial y a)).flatMap (trial 0 b)

theorem first : (three 0 0 (0,0,0) (0,0,0)).all
  (fun s => s.1+s.2 == 0) = true := by decide

theorem second : ∀ x y : F, (x=0 ∨ y=0) →
    (three x y (0,0,2) (0,0,1)).all (fun s => s.1+s.2 != 0) = true := by decide

#print axioms eliminate
#print axioms flux
#print axioms zero
#print axioms two
#print axioms period
#print axioms first
#print axioms second
end CyclicTernaryStrip
