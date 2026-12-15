import ParallelTernaryReadings

open JoiningStrips ParallelReadings

namespace ChangedSeparator

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

def side (z : F) : Pair := (z, 2-z)

def l (p q : Pair) (z : F) : Bool :=
  moves q p && walks (active p q) (1,1) (side z)

def r (p q : Pair) (z : F) : Bool :=
  moves q p && walks (active p q) (side z) (1,1)

theorem leftReturn : ∀ a b c d z : F,
    l (a,b) (c,d) z = true → l (a,b) (a,b) z = true ∧
    ((a,b)=(c,d) ∨ ((a,b)=(0,2) ∧ (c,d)=(1,1)) ∨
       ((a,b)=(2,2) ∧ (c,d)=(1,0))) := by
  decide +kernel

theorem rightReturn : ∀ a b c d z : F,
    r (a,b) (c,d) z = true → (a,b)=(c,d) := by
  decide +kernel

def left (first : Bool) (x z : F) : Bool :=
  trits.any (fun b => (!first || x+b == 0) && l (x,b) (x,b) z)

def right (y z : F) : Bool := trits.any (fun b => r (y,b) (y,b) z)

theorem nested : ∀ (first : Bool) (z : F),
    (left first 1 z = true → left first 0 z = true) ∧
    (left first 0 z = true → left first 2 z = true) := by
  decide +kernel

theorem common : ∀ (first : Bool) (x : F), left first x 1 = true ∧ right x 1 = true := by
  decide +kernel

def middle : List Col :=
  [(0,1,0,0,0),(2,0,0,0,0),(1,1,1,0,0),(1,1,1,0,0)]

def admitted (first : Bool) (x y : F) : Bool :=
  trits.any fun a => trits.any fun b =>
    left first x a && walks middle (side a) (side b) && right y b

theorem missing : ∀ (first : Bool) (x y : F),
    admitted first x y = !(x == 1 && y == 2) := by
  decide +kernel

def accepts (M : F → F → Prop) (first : Bool) (x y : F) : Prop :=
  ∃ z t, left first x z = true ∧ M z t ∧ right y t = true

theorem uniqueValue (M : F → F → Prop) (first : Bool) (f : F → F)
    (exactTest : ∀ x y, accepts M first x y ↔ y=f x) : f 1 = f 0 ∧ f 1 = f 2 := by
  obtain ⟨z,t,hz,ht,hy⟩ := (exactTest 1 (f 1)).mpr rfl
  have h := nested first z
  exact ⟨(exactTest 0 (f 1)).mp ⟨z,t,h.1 hz,ht,hy⟩,
        (exactTest 2 (f 1)).mp ⟨z,t,h.2 (h.1 hz),ht,hy⟩⟩

#print axioms leftReturn
#print axioms rightReturn
#print axioms nested
#print axioms common
#print axioms missing
#print axioms uniqueValue
end ChangedSeparator
