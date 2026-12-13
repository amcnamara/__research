/-! Two deleted, nonadjacent vertices of the Petersen graph.
The residual graph has a single midpoint 1 between the two central
ports, adjacent to the short-arm vertex 6 of the remaining theta.
The outer terminals at one end are 4 and 5 and at the other 3 and 7.
The free internal colors are x on 6-8 and y on 3-8. -/

namespace PetersenTransferAtTheCoupledMarker

def col (i : Fin 3) := i.val + 1

def sum (a b c : Fin 3) := col a ^^^ col b ^^^ col c

def entry (a b c d e f : Fin 3) (x y : Nat) : Nat :=
  let h := col a ^^^ col d
  let i := col e ^^^ y
  let j := x ^^^ y
  let k := col c ^^^ j
  if h != 0 && (x ^^^ h) != 0 && i != 0 && (col b ^^^ i) != 0 &&
     j != 0 && k != 0 && (k ^^^ col f) != 0 &&
     ((x ^^^ h) ^^^ (col b ^^^ i) ^^^ (k ^^^ col f)) == 0 then 1 else 0

def numExtensions (a b c d e f : Fin 3) : Nat :=
  let w := entry a b c d e f
  w 1 1 + w 1 2 + w 1 3 + w 2 1 + w 2 2 + w 2 3 + w 3 1 + w 3 2 + w 3 3

set_option maxHeartbeats 4000000 in
theorem transfer : ∀ a b c d e f : Fin 3,
    numExtensions a b c d e f =
      if sum a b c != 0 && sum a b c == sum d e f &&
         (col a == sum a b c) != (col d == sum a b c) then 1 else 0 := by
  decide +kernel

#print axioms transfer
end PetersenTransferAtTheCoupledMarker
