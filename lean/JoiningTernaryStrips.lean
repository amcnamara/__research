import Std

namespace JoiningStrips

abbrev F := Fin 3
abbrev Pair := F × F
abbrev Col := F × F × F × F × F

def trits : List F := [0,1,2]

def step (c : Col) (r : Pair) : List Pair :=
  let (u,v,d,p,q) := c
  let (x,y) := r
  trits.filterMap fun X =>
    let b := x+u+p-X
    let Y := y+v+b+d-q
    if (x+u == p || X == b) && (y+v == b+d || Y == q) then some (X,Y) else none

def walks : List Col → Pair → Pair → Bool
  | [], x, y => x == y
  | c::cs, x, y => (step c x).any (fun z => walks cs z y)

def trace (cs : List Col) : Bool :=
  trits.any (fun x => trits.any (fun y => walks cs (x,y) (x,y)))

def stationary (x y : F) : List Col :=
  [(2,2,1,0,y),(2,0,0,x,0-y),(2,1,0,0-x,0),(2,0,1,0,0),
   (0,1,1,0,0),(1,2,2,0,0),(0,1,0,0,0)]

def minusOne (x y : F) : List Col :=
  [(0,2,0,0,y),(1,2,2,0,0-y),(2,0,2,x,0),(0,1,1,0-x,0),
   (0,0,0,0,0),(0,1,2,0,0),(0,0,2,0,0)]

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem equal : ∀ x y : F, trace (stationary x y) = (x == y) := by
  decide +kernel

theorem decrement : ∀ x y : F, trace (minusOne x y) = (y == x-1) := by
  decide +kernel

theorem longRows : ∀ x y z w : F,
    walks [(1,2,0,0,0),(1,2,0,0,0),(1,2,0,0,0),(1,2,0,0,0)] (x,y) (z,w) =
    walks [(1,2,0,0,0),(1,2,0,0,0)] (x,y) (z,w) ∧
    walks [(1,0,2,0,0),(1,0,2,0,0),(1,0,2,0,0),(1,0,2,0,0)] (x,y) (z,w) =
    walks [(1,0,2,0,0),(1,0,2,0,0)] (x,y) (z,w) := by
  decide +kernel

def stableExtra (x y : F) : List Col :=
  stationary x y ++ [(1,2,0,0,0),(1,2,0,0,0)]

def minusExtra (x y : F) : List Col :=
  (minusOne x y).take 6 ++ [(1,0,2,0,0),(1,0,2,0,0),(0,0,2,0,0)]

theorem longer : ∀ x y : F, trace (stableExtra x y) = (x == y) ∧
    trace (minusExtra x y) = (y == x-1) := by
  decide +kernel

theorem splice (a b : List Col) (x y : Pair) :
    walks (a ++ b) x y = true ↔
    ∃ z, walks a x z = true ∧ walks b z y = true := by
  induction a generalizing x with
  | nil => simp [walks]
  | cons c a ih =>
    simp only [List.cons_append, walks, List.any_eq_true, ih]
    constructor
    · rintro ⟨w, hw, z, hz, hy⟩
      exact ⟨z, ⟨w,hw,hz⟩, hy⟩
    · rintro ⟨z, ⟨w,hw,hz⟩, hy⟩
      exact ⟨w,hw,z,hz,hy⟩

theorem inside (a b s t : List Col) (h : ∀ x y, walks s x y = walks t x y)
    (x y : Pair) :
    walks (a ++ (s ++ b)) x y = true ↔ walks (a ++ (t ++ b)) x y = true := by
  simp only [splice, h]

theorem ordered (x y : F)
    (h : ∀ z, trace (stationary x z) = trace (stationary y z)) : x = y := by
  have p := h y
  simpa only [equal, beq_self_eq_true, beq_iff_eq] using p

#print axioms longer
#print axioms splice
#print axioms inside
#print axioms ordered

def same : Nat → F → F → Prop
 | 0, x, y => y = x
 | n+1, x, y => ∃ z, trace (stationary x z) = true ∧ same n z y

theorem noCycle (n : Nat) (x y : F)
    (move : trace (minusOne x y) = true) (rest : same n y x) : False := by
  have eq : ∀ k a b, same k a b → b = a := by
    intro k
    induction k with
    | zero => exact fun _ _ h => h
    | succ n ih =>
      intro a b h
      obtain ⟨z,p,q⟩ := h
      rw [equal, beq_iff_eq] at p
      exact (ih z b q).trans p.symm
  rw [decrement, beq_iff_eq] at move
  have ne : ∀ z : F, z ≠ z-1 := by decide
  exact ne x ((eq n y x rest).trans move)

#print axioms equal
#print axioms decrement
#print axioms longRows
#print axioms noCycle

end JoiningStrips
