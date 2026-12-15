import JoiningTernaryStrips

open JoiningStrips
namespace ParallelReadings

def fixed : List Col :=
  [(1,1,1,0,0),(2,0,0,0,0),(0,0,0,0,0),(1,2,1,0,0)]

def active (p q : Pair) : List Col :=
  [(2,0,0,0,q.1),(2,1,1,p.1,q.2),(2,0,1,p.2,0)]

def moves (p q : Pair) := walks (active p q) (1,1) (1,1)

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem reset : ∀ a b c d : F,
    walks fixed (a,b) (c,d) = (a == 1 && b == 1 && c == 1 && d == 1) := by
  decide +kernel

theorem seven : ∀ a b : F, moves (a,b) (a,b) = (a != 1 || b == 2) := by
  decide +kernel

theorem zeroTotal : ∀ a b : F, moves (a,0-a) (b,0-b) = (a == b) := by
  decide +kernel

theorem transitive : ∀ a b c d x y : F,
    moves (a,b) (c,d) = true → moves (c,d) (x,y) = true →
    moves (a,b) (x,y) = true := by
  decide +kernel

theorem antisymmetric : ∀ a b c d : F,
    moves (a,b) (c,d) = true → moves (c,d) (a,b) = true →
    (a,b) = (c,d) := by
  decide +kernel

def chain : Nat → Pair → Pair → Prop
  | 0, p, q => moves p q = true
  | n+1, p, q => ∃ r, moves p r = true ∧ chain n r q

theorem shortcuts (n : Nat) (p q : Pair) (w : chain n p q) : moves p q = true := by
  induction n generalizing p with
  | zero => exact w
  | succ n ih =>
    obtain ⟨r,u,v⟩ := w
    exact transitive p.1 p.2 r.1 r.2 q.1 q.2 u (ih r v)

theorem returnAlong (n : Nat) (p q : Pair)
    (start : moves p q = true) (finish : chain n q p) : p = q := by
  exact antisymmetric p.1 p.2 q.1 q.2 start (shortcuts n q p finish)

theorem retain {b : Nat} {State : Type}
    (store : (Fin b → Pair) → State)
    (accept : State → Fin b → Bool → F → Prop)
    (admitted : (Fin b → Pair) → Prop)
    (right : ∀ w, admitted w → ∀ j i t, accept (store w) j i t ↔
      (if i then (w j).1 else (w j).2) = t)
    (w z : Fin b → Pair) (hw : admitted w) (hz : admitted z)
    (same : store w = store z) : w = z := by
  funext j
  apply Prod.ext
  · have h := (right z hz j true (z j).1).mpr rfl
    rw [← same] at h
    exact (right w hw j true (z j).1).mp h
  · have h := (right z hz j false (z j).2).mpr rfl
    rw [← same] at h
    exact (right w hw j false (z j).2).mp h

#print axioms reset
#print axioms seven
#print axioms zeroTotal
#print axioms transitive
#print axioms antisymmetric
#print axioms shortcuts
#print axioms returnAlong
#print axioms retain
end ParallelReadings
