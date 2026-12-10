import Std

namespace CyclicPlanarPortMultiplicities

abbrev Entry := Int × Nat

def join (a b : Entry) : Entry := (a.1 + b.1, a.2 * b.2)

def best (a b : Entry) : Entry :=
  if a.1 < b.1 then a else if b.1 < a.1 then b else (a.1, a.2 + b.2)

/-- An exterior contribution can be moved across a minimizing message, including a tie. -/
theorem join_best (z a b : Entry) : join z (best a b) = best (join z a) (join z b) := by
  rcases z with ⟨ez, nz⟩
  rcases a with ⟨ea, na⟩
  rcases b with ⟨eb, nb⟩
  by_cases ab : ea < eb
  · have h : ez + ea < ez + eb := by omega
    simp [join, best, ab, h]
  · have h : ¬ez + ea < ez + eb := by omega
    by_cases ba : eb < ea
    · have h' : ez + eb < ez + ea := by omega
      simp [join, best, ab, ba, h, h']
    · have h' : ¬ez + eb < ez + ea := by omega
      simp [join, best, ab, ba, h, h', Nat.mul_add]

private def hot : List Entry := [(-153,486), (-154,4860), (-154,4860), (-156,2673)]
private def cold : List Entry := [(-26,2673), (-26,4860), (-26,4860), (-27,486)]
private def marked : List Entry := [(-15,3), (-15,3), (-13,4), (-13,3)]
private def bare : List Entry := [(-5,6), (-5,3), (-5,3), (-4,9)]

private def value (close : Bool) (i : Nat) : Entry :=
  let a := i % 4
  let b := i / 4 % 4
  let c := i / 16 % 4
  let left := join hot[a]! (join cold[b]! cold[c]!)
  let path := join marked[2*(a/2)+b%2]! bare[2*(b/2)+c%2]!
  join (join left path) (if close then marked[2*(a%2)+c/2]! else (0,1))

private def report (close : Bool) : Entry :=
  ((List.range 64).map (value close)).foldl best (100,0)

set_option maxRecDepth 12000 in
/-- Direct original port tables of the three-diamond ring with 70 marked spins. -/
theorem actual_ring : report true = (-241,105378373008) ∧
    report false = (-227,554872233690) := by decide

/-- No open-chain minimizing port word extends to a minimum after closing the seam. -/
theorem disjoint_ports : (List.range 64).all (fun i =>
    !((value true i).1 == -241 && (value false i).1 == -227)) = true := by decide

/-- Either retained seam adds twice its own hot bit after a constant. The empty
port is uniquely optimal with both seams and loses a full unit whenever any is removed. -/
private def hotCost (mask state : Nat) : Int :=
  hot[state]!.1 + 2 * Int.ofNat ((mask % 2)*(state % 2) + (mask / 2)*(state / 2))

theorem every_opening : (List.range 4).all (fun s =>
    (s == 0 || hotCost 3 0 < hotCost 3 s)) = true ∧
    (List.range 3).all (fun m => (List.range 4).any (fun s =>
         hotCost m s + 1 ≤ hotCost m 0)) = true := by decide

#print axioms join_best
#print axioms actual_ring
#print axioms disjoint_ports
#print axioms every_opening
/-- The two old ports are the low two bits of the first diamond's state. -/
private def sector (opposed : Bool) : Entry :=
  (((List.range 64).filter (fun i => (((i % 4 == 1) || (i % 4 == 2)) == opposed))).map
    (value true)).foldl best (100, 0)

set_option maxRecDepth 12000 in
theorem measured_bundle_xor : sector false = (-241, 105378373008) ∧
    sector true = (-240, 2221210803600) := by decide

/-- At a free original or interior site, changing zero to one costs at most
five in either direction, also for a port-fixed induced subgraph. -/
theorem flip_price (neighbors field : Int) (hn : 0 ≤ neighbors) (hd : neighbors ≤ 3)
    (hf : field = 0 ∨ field = 1) :
    -5 ≤ 2*neighbors - 1 - 4*field ∧ 2*neighbors - 1 - 4*field ≤ 5 := by
  rcases hf with h | h <;> omega

/-- The clean-deficit identity charges three per changed unit of full energy. -/
theorem measured_deficit (D baseFloor fixedEnergy trial shift budget d : Int)
    (h1 : D ≤ trial + 3*(fixedEnergy - shift))
    (h2 : fixedEnergy ≤ baseFloor + 5*d)
    (h3 : trial + 3*(baseFloor - shift) ≤ budget) :
    D ≤ budget + 15*d := by omega

#print axioms measured_bundle_xor
#print axioms flip_price
#print axioms measured_deficit
end CyclicPlanarPortMultiplicities
