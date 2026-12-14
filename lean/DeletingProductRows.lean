/-!
Enumerate all legal affine tests for each nonzero direction of a binary
truth table. Bit x is the value at x. Coordinate 0 is least significant.
-/
namespace DeletingProductRows

def full : Nat := 0xffffffff
def a : Nat := 0xaaaaaaaa
def b : Nat := 0xcccccccc
def c : Nat := 0xf0f0f0f0
def d : Nat := 0xff00ff00
def e : Nat := 0xffff0000

def rows : List Nat :=
  [a &&& (b ^^^ c ^^^ e), b &&& (full ^^^ e),
   (c ^^^ d) &&& (full ^^^ d ^^^ e), d &&& (full ^^^ a ^^^ c ^^^ e),
   (b ^^^ c ^^^ d ^^^ e) &&& (a ^^^ b ^^^ c ^^^ d)]

def deletions : List Nat :=
  (List.range 5).map fun i =>
    full ^^^ ((rows.eraseIdx i).foldl (· ||| ·) 0)

def forms (n : Nat) : List Nat :=
  ([full,a,b,c,d,e].take (n+1)).foldl
    (fun t w => t ++ t.map (· ^^^ w)) [0]

def flip (s v j mask : Nat) : Nat :=
  if v &&& j == 0 then s else
  ((s &&& mask) >>> j) ||| ((s &&& (full ^^^ mask)) <<< j)

def shifted (s v : Nat) : Nat :=
  flip (flip (flip (flip (flip s v 1 a) v 2 b) v 4 c) v 8 d) v 16 e

def legal (n s v : Nat) : List Nat :=
  let lost := s &&& (full ^^^ shifted s v)
  (forms n).filter fun g =>
    ((g ^^^ (g >>> v)) &&& 1 == 1) && (g &&& lost == 0)

def covers (n s : Nat) : List Nat :=
  (List.range (2^n)).filter fun v =>
    let hs := legal n s v
    hs.any fun g => hs.any fun h => (g &&& h &&& s == 0)

/-- Project along 6 by setting its coordinate 1 to zero. -/
def project (s : Nat) : Nat :=
  (List.range 32).foldl (fun z x =>
    if s &&& (1 <<< x) == 0 then z else
    let y := if x &&& 2 == 0 then x else x ^^^ 6
    z ||| (1 <<< ((y &&& 1) ||| ((y >>> 1) &&& 14)))) 0

theorem tables : deletions =
    [0x807d1203,0x7d1203,0x57d1203,0x507d1203,0x207d1203] := by decide

set_option maxHeartbeats 4000000 in
theorem first : deletions.map (covers 5) = [[],[6],[],[],[]] := by
  rw [tables]
  decide +kernel

theorem next : project 0x7d1203 = 0xd63 ∧ covers 4 0xd63 = [] := by
  decide +kernel

#print axioms tables
#print axioms first
#print axioms next

end DeletingProductRows
