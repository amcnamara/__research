import Std

namespace MeasuredPlanarOrnamentCodes

abbrev Entry := Int × Nat

def best (a b : Entry) : Entry :=
  if a.2 = 0 then b else if b.2 = 0 then a else
  if a.1 < b.1 then a else if b.1 < a.1 then b else (a.1, a.2 + b.2)

def bit (n j : Nat) : Nat := n / (2^j) % 2

def ornamentEnergy (attachment word : Nat) : Int :=
  let p := bit word 0
  let x := bit word 1
  let y := bit word 2
  let z := bit word 3
  let t := bit word 4
  let pairs := attachment*p + p*x + p*y + x*z + x*t + y*z + y*t + z*t
  (2*pairs : Nat) - (p+x+y+z+t : Int)

/-- The five-site rooted ornament. Modes one and two read its root and twin parity.
Mode three reads both, packing the root as the high bit. -/
def ornament (attachment mode required : Nat) : Entry :=
  (List.range 32).foldl (fun acc word =>
    let p := bit word 0
    let x := bit word 1
    let y := bit word 2
    let mark := if mode = 0 then 0 else if mode = 1 then p else if mode = 2 then (x+y)%2
                else 2*p + (x+y)%2
    if mark = required then best acc (ornamentEnergy attachment word,1) else acc) (0,0)

/-- Two independent ornaments attach to the middle vertices of the three-edge path. -/
def edge (flat : Bool) (endpoints required : Nat) : Entry :=
  (List.range 8).foldl (fun acc state =>
    let a := bit state 0
    let b := bit state 1
    let left := bit state 2
    let right := (left+required)%2
    let u := bit endpoints 1
    let v := bit endpoints 0
    let first := ornament a (if flat then 1 else 2) left
    let second := ornament b (if flat then 1 else 0) right
    let link : Int := (2*(u*a+a*b+v*b) : Nat) - (a+b : Int)
    best acc (link+first.1+second.1, first.2*second.2)) (0,0)

def table (flat : Bool) := (List.range 4).map (fun uv => (edge flat uv 0, edge flat uv 1))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem original_weighted_feature : table false = [
    ((-5,6),(-4,8)), ((-5,3),(-4,6)), ((-5,3),(-4,2)), ((-4,9),(-3,6))] := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem original_flat_feature : table true = [
    ((-5,2),(-5,4)), ((-5,1),(-5,2)), ((-5,1),(-5,2)), ((-4,5),(-4,4))] := by decide

#print axioms original_weighted_feature
#print axioms original_flat_feature

/-- Two simultaneous features on one physical edge, with the twin as the high result bit. -/
def jointEdge (endpoints required : Nat) : Entry :=
  (List.range 8).foldl (fun acc state =>
    let a := bit state 0
    let b := bit state 1
    let leftRoot := bit state 2
    let first := ornament a 3 (2*leftRoot + bit required 1)
    let second := ornament b 1 ((leftRoot + bit required 0)%2)
    let link : Int := (2*(bit endpoints 1*a+a*b+bit endpoints 0*b) : Nat) - (a+b : Int)
    best acc (link+first.1+second.1, first.2*second.2)) (0,0)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem original_joint_features :
    (List.range 4).map (fun uv => (List.range 4).map (jointEdge uv)) = [
      [(-5,2),(-5,4),(-4,4),(-4,4)],
      [(-5,1),(-5,2),(-4,2),(-4,4)],
      [(-5,1),(-5,2),(-4,2),(-3,6)],
      [(-4,5),(-4,4),(-3,2),(-3,4)]] := by decide

#print axioms original_joint_features

def ornamentGrounds (attachment : Nat) : List Nat :=
  let floor := (ornament attachment 0 0).1
  (List.range 32).filter fun word => ornamentEnergy attachment word == floor

/-- All original twelve-site words at the mixed-endpoint energy minus five. -/
def mixedGrounds (endpoints : Nat) : List Nat :=
  (List.range 4).flatMap fun state =>
    let a := bit state 0
    let b := bit state 1
    let link : Int := (2*(bit endpoints 1*a+a*b+bit endpoints 0*b) : Nat) - (a+b : Int)
    if link+(ornament a 0 0).1+(ornament b 0 0).1 == -5 then
      (ornamentGrounds a).flatMap fun left =>
        (ornamentGrounds b).map fun right => state+4*left+128*right
    else []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem original_mixed_ground_words :
    (mixedGrounds 1, mixedGrounds 2) = ([793,1177,2201],[794,806,838]) := by decide

def namedGroundDigits (endpoints first : Nat) : List Nat :=
  (mixedGrounds endpoints).map fun word =>
    4*(bit word 0)+2*(bit word first)+bit word (first+1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem original_middle_and_adjacent_digits :
    (namedGroundDigits 1 10, namedGroundDigits 2 5) = ([4,6,5],[0,2,1]) := by decide

#print axioms original_mixed_ground_words
#print axioms original_middle_and_adjacent_digits

def portDigits (active inactive w : Nat) : Nat × Nat × Nat :=
  (4*bit w (active+3)+2*bit w (active+4)+bit w (active+2),
   2*bit w (active+5)+bit w (active+6),
   2*bit w (inactive+5)+bit w (inactive+6))

/-- Separate single-use ports for the alternating source, graph-edge constraint, and shore guard. -/
theorem original_disjoint_port_digits :
    ((mixedGrounds 1).map (portDigits 5 0), (mixedGrounds 2).map (portDigits 0 5)) =
    ([(6,0,0),(1,2,0),(1,1,0)],[(6,0,0),(1,2,0),(1,1,0)]) := by
  have h₁ := congrArg Prod.fst original_mixed_ground_words
  have h₂ := congrArg Prod.snd original_mixed_ground_words
  change mixedGrounds 1 = _ at h₁
  change mixedGrounds 2 = _ at h₂
  rw [h₁,h₂]
  decide

#print axioms original_disjoint_port_digits

def andExtensions (a b : Nat) : List Nat :=
  (List.range 16).filter fun w =>
    bit w 1 + bit w 2 + a == 1 &&
    bit w 3 + bit w 0 + (1-a) == 1 &&
    bit w 2 + bit w 0 + (1-b) == 1

/-- The output occupies bit zero and the three auxiliary values occupy bits one to three. -/
theorem unique_and_extensions :
    [andExtensions 0 0, andExtensions 0 1, andExtensions 1 0, andExtensions 1 1] =
    [[2],[4],[8],[1]] := by decide

#print axioms unique_and_extensions
end MeasuredPlanarOrnamentCodes
