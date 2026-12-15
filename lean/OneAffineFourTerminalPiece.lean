import Std

namespace FourPorts

abbrev F := Fin 3

def cell (x y z t : F) : Bool :=
  x + y == z + t && (x == y || z == t)

def tile (x y z t a b c d e f : F) : Bool :=
  cell x a f d && cell b y a c && cell c d e t && cell e f z b

-- This only asserts the positive direction. Adding the four conservation
-- equations gives the reverse immediately.
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
theorem fullPlane : ∀ x y t : F, ∃ a b c d e f : F,
    tile x y (x+y-t) t a b c d e f = true := by
  have noMiss : ∀ x y t : F, ¬(∀ a b c d e f : F,
      tile x y (x+y-t) t a b c d e f ≠ true) := by decide +kernel
  intro x y t
  apply Classical.byContradiction
  intro h
  apply noMiss x y t
  intro a b c d e f h'
  exact h ⟨a,b,c,d,e,f,h'⟩

def mark (x : F) := if x = 1 then 1 else 0
def nz (x : F) := if x = 0 then 0 else 1
def triple (s x y z t : F) :=
  if nz (s+x) + nz (s+y) + nz (s+z) + nz (s+t) = 3 then 1 else 0

set_option maxHeartbeats 2000000 in
theorem cost : ∀ y a b c d e f : F, tile 1 y (1+y) 0 a b c d e f = true →
    ¬(1=a ∧ b=y ∧ c=d ∧ e=f) ∧
    ¬(f=d ∧ a=c ∧ e=0 ∧ 1+y=b) ∧
    ∀ s : F, 2 + mark s ≤ triple s 1 a f d + triple s b y a c +
      triple s c d e 0 + triple s e f (1+y) b + mark (s+y) := by
  decide +kernel

def total (t : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total t n + t n

theorem sumCost (s : Nat → F) (t : Nat → Nat)
    (step : ∀ i, 2 + mark (s i) ≤ t i + mark (s (i+1)))
    (n : Nat) : 2*n + mark (s 0) ≤ total t n + mark (s n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    have := step n
    omega

-- Failure of rank surplus requires equality in both boundary counts.
theorem tight (cross s u lost bal : Nat)
    (cs : 4*s ≤ cross) (cu : 4*u ≤ cross)
    (deficit : cross + 2*(lost+bal) ≤ 2*(s+u)) :
    4*s = cross ∧ 4*u = cross ∧ lost = 0 ∧ bal = 0 := by
  omega

theorem noBridge (p q : Nat) (hp : 4 ≤ p+1) (hq : 4 ≤ q+1) (h : p+q=4) :
    False := by omega

#print axioms fullPlane
#print axioms cost
#print axioms sumCost
#print axioms tight
#print axioms noBridge

end FourPorts
