import Std

namespace TwoIndependentStripReadings

abbrev F := Fin 3
local instance : Neg F := ⟨fun x => 0-x⟩
abbrev State := F × F
def cell (x y z t : F) : Bool :=
  (x+y == z+t) && (x == y || z == t)

def trits : List F := [0,1,2]
abbrev Column := F × F × F × F × F
def transfer (s : State) (c : Column) : List State :=
  let (x,y) := s
  let (u,v,d,p,q) := c
  trits.filterMap fun X =>
    let b := x+u+p-X
    let Y := y+v+b+d-q
    if cell (x+u) p X b && cell (y+v) (b+d) Y q then some (X,Y) else none

def paths (s : State) (ops : List Column) : List State :=
  ops.foldl (fun a c => a.flatMap (fun t => transfer t c)) [s]


def atState (v : F) : State := (v,-v)
def empty (u v d : F) : Column := (u,v,d,0,0)
def O : Column := empty 0 0 0
def A : State := (1,1)
def pass (s : State) (ops : List Column) (t : State) : Prop := (paths s ops).contains t = true

def resetter : List Column := [empty 1 1 1, empty 2 0 0, O, empty 1 2 1]
def start : List Column := [O, empty 0 0 2, empty 2 1 0, empty 0 2 0]
def stop : List Column := [O, O, empty 0 0 2, empty 0 2 1]
def W (c : F) : List Column := [empty (1+c) (2-c) 0, O, O, empty 1 2 0]

def U (r a b : F) : List Column :=
  [(0,0,0,-r,a), (0,0,0,0,b), O, empty 0 0 1]
def E (a b c d : F) : List Column :=
  [(0,0,0,0,c), (0,0,0,a-1,d), (0,1,0,b-1,0), O]
def G (r c d : F) : List Column :=
  [O, (0,0,0,c,0), (1,0,1,d,-r), empty 0 1 0]

set_option maxHeartbeats 10000000

theorem reset : ∀ i j m n : F, pass (i,j) resetter (m,n) ↔ (i,j) = A ∧ (m,n) = A := by
  unfold pass
  decide

theorem entry : ∀ i j : F, pass A start (i,j) ↔ (i,j) = atState 1 ∨ (i,j) = atState 2 := by
  unfold pass
  decide

theorem accept : ∀ i j : F, pass (i,j) stop A ↔ (i,j) = atState 0 ∨ (i,j) = atState 1 := by
  unfold pass
  decide

theorem pad : pass A [empty 1 1 1] A := by
  unfold pass
  decide

theorem carry : ∀ i j m n c : F, pass (i,j) (W c) (m,n) ↔
    (i,j) = atState i ∧ (m,n) = atState (i+c) := by
  unfold pass
  decide

theorem split : ∀ r a b : F,
    pass A (U r a b) A ↔ r ≠ 0 ∧ a = r+1 ∧ b = r := by
  unfold pass
  decide

theorem merge : ∀ r c d : F,
    pass A (G r c d) A ↔ r ≠ 0 ∧ c = r ∧ d = r := by
  unfold pass
  decide

theorem transport : ∀ x r y : F, x ≠ 0 → r ≠ 0 →
    (pass (atState x) (E (r+1) r r r) (atState y) ↔ y = x-1) := by
  unfold pass
  decide

-- There is an unwanted exit of the unguarded block, even after
-- projecting the ordered horizontal readings onto states of sum zero.
theorem extra : ∀ x r : F, x ≠ 0 → r ≠ 0 →
    pass (atState x) (E (r+1) r 0 (-r)) (atState (r-1)) := by
  unfold pass
  decide

theorem crossing (x r a b c d y : F) (hx : x ≠ 0) :
    (pass A (U r a b) A ∧ pass A (G r c d) A ∧
     pass (atState x) (E a b c d) (atState y)) ↔
      r ≠ 0 ∧ a = r+1 ∧ b = r ∧ c = r ∧ d = r ∧ y = x-1 := by
  rw [split,merge]
  constructor
  · rintro ⟨⟨hr,ha,hb⟩,⟨_,hc,hd⟩,he⟩
    subst a b c d
    exact ⟨hr,rfl,rfl,rfl,rfl,(transport x r y hx hr).mp he⟩
  · rintro ⟨hr,ha,hb,hc,hd,hy⟩
    subst a b c d
    exact ⟨⟨hr,rfl,rfl⟩,⟨hr,rfl,rfl⟩,(transport x r y hx hr).mpr hy⟩

-- Cut the last wire. Its two ends are now independent parameters r and t.
-- The equality below must follow from the three groups themselves.
theorem openVertical : ∀ x r t y : F, x ≠ 0 → r ≠ 0 → t ≠ 0 →
    (pass (atState x) (E (r+1) r t t) (atState y) ↔ t = r ∧ y = x-1) := by
  unfold pass
  decide

theorem crossingOpen (x r t a b c d y : F) (hx : x ≠ 0) :
    (pass A (U r a b) A ∧ pass A (G t c d) A ∧
      pass (atState x) (E a b c d) (atState y)) ↔
      t = r ∧ r ≠ 0 ∧ a = r+1 ∧ b = r ∧ c = r ∧ d = r ∧ y = x-1 := by
  have h := crossing x r a b c d y hx
  constructor
  · rintro ⟨hu,hg,he⟩
    obtain ⟨hr,ha,hb⟩ := (split r a b).mp hu
    obtain ⟨ht,hc,hd⟩ := (merge t c d).mp hg
    have eq : t = r := by
      rw [ha,hb,hc,hd] at he
      exact ((openVertical x r t y hx hr ht).mp he).1
    rw [eq] at hg
    exact ⟨eq,h.mp ⟨hu,hg,he⟩⟩
  · rintro ⟨eq,rest⟩
    rw [eq]
    exact h.mpr rest

theorem return_index (k j : Nat) (h : 1 ≤ k) :
    j+(k-1)+(k-1)+2+k = j+3*k := by omega

#print axioms reset
#print axioms entry
#print axioms accept
#print axioms pad
#print axioms carry
#print axioms split
#print axioms merge
#print axioms transport
#print axioms extra
#print axioms crossing
#print axioms openVertical
#print axioms crossingOpen
#print axioms return_index

end TwoIndependentStripReadings
