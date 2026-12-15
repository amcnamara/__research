import Std

namespace TwoArcs

abbrev F := Fin 3
abbrev Table := F → F → F → Bool

def start : Table := fun p q s => p == q && s == 0

/-- Append q and accumulate its contribution to s. -/
def step (w : F) (R : Table) : Table := fun p q s =>
  (R p w (s-q)) || (q == 0 && (R p 0 s || R p 1 s || R p 2 s))

def reach (w : F) : Nat → Table
 | 0 => start
 | n+1 => step w (reach w n)

/-- c counts all appended positions except the last, reduced modulo three. -/
def stable (w c : F) : Table := fun p q s =>
  w == 0 || (if p == w then (q == 0 || s == c*w+q)
    else (q == 0 && s == 0))

set_option maxHeartbeats 8000000

theorem atFour (w : F) : reach w 4 = stable w 0 := by
  funext p q s
  revert w p q s
  decide +kernel

theorem next (w c : F) : step w (stable w c) = stable w (c+1) := by
  funext p q s
  revert w c p q s
  decide +kernel

theorem holds (w : F) (m : Nat) : reach w (4+m) = stable w (⟨m%3, Nat.mod_lt m (by decide)⟩) := by
  induction m with
  | zero => exact atFour w
  | succ m ih =>
    rw [← Nat.add_assoc, reach, ih, next]
    apply congrArg (stable w)
    apply Fin.ext
    change (m%3+1)%3=(m+1)%3
    omega

theorem threeMore (w : F) (m : Nat) : reach w (4+m+3) = reach w (4+m) := by
  rw [Nat.add_assoc, holds, holds]
  apply congrArg (stable w)
  apply Fin.ext
  change (m+3)%3=m%3
  omega

/-- Over one half, the jump before the first is p, with weight v.
After the first come five more positions and a multiple of three. -/
def half (w v p q s : F) : Bool :=
  stable w 1 0 q s ||
  (p == v && (stable w 1 1 q (s-1) || stable w 1 2 q (s-2)))

def both (t p q s : F) : Bool :=
  half (0-t) (1-t) q p s && half (1-t) (0-t) p q (0-s)

theorem missing : ∀ t p q s : F, both t p q s = true →
    (s+p+t,0-q-t) ≠ ((0,1) : F × F) := by
  decide +kernel

theorem possible : ∀ x y : F, (x,y) ≠ ((0,1) : F × F) →
    ¬ (∀ t p q s : F, both t p q s = true → (x,y) ≠ (s+p+t,0-q-t)) := by
  decide +kernel

def segment (w v : F) (m : Nat) : Table := fun p q s =>
  reach w (5+3*m) 0 q s || (p == v &&
    (reach w (5+3*m) 1 q (s-1) || reach w (5+3*m) 2 q (s-2)))

theorem uniform (w v : F) (m : Nat) : segment w v m = half w v := by
  have table : reach w (5+3*m) = stable w 1 := by
    induction m with
    | zero => exact holds w 1
    | succ m ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      have h := threeMore w (1+3*m)
      rw [← Nat.add_assoc] at h
      exact h.trans ih
  funext p q s
  simp only [segment, table, half]

#print axioms uniform
#print axioms possible
#print axioms holds
#print axioms threeMore
#print axioms missing
end TwoArcs
