import Std

namespace PairedStripSections

variable {S A : Type}

abbrev Step (S A : Type) := A → S → S → Prop

def side (pick : Step S A × Step S A → Step S A) :
    List (Step S A × Step S A) → List A → S → S → Prop
  | [], [], x, u => x = u
  | e::es, a::as, x, u => ∃ y, pick e a x y ∧ side pick es as y u
  | _, _, _, _ => False

def together : List (Step S A × Step S A) → S → S → S → S → Prop
  | [], x, y, u, v => x = u ∧ y = v
  | e::es, x, y, u, v =>
    ∃ a z w, e.1 a x z ∧ e.2 a y w ∧ together es z w u v

theorem synchronize (es : List (Step S A × Step S A)) (x y u v : S) :
    together es x y u v ↔ ∃ as, side Prod.fst es as x u ∧ side Prod.snd es as y v := by
  induction es generalizing x y with
  | nil =>
    constructor
    · intro h
      exact ⟨[],h.1,h.2⟩
    · rintro ⟨_|⟨a,as⟩,h,k⟩
      · exact ⟨h,k⟩
      · exact False.elim h
  | cons e es ih =>
    constructor
    · rintro ⟨a,z,w,f,g,t⟩
      obtain ⟨as,h,k⟩ := (ih z w).mp t
      exact ⟨a::as,⟨z,f,h⟩,w,g,k⟩
    · rintro ⟨as,h,k⟩
      cases as with
      | nil => exact False.elim h
      | cons a as =>
        obtain ⟨z,f,H⟩ := h
        obtain ⟨w,g,K⟩ := k
        exact ⟨a,z,w,f,g,(ih z w).mpr ⟨as,H,K⟩⟩

theorem close (es : List (Step S A × Step S A)) (x y : S) :
    together es x y y x ↔ ∃ as, side Prod.fst es as x y ∧ side Prod.snd es as y x :=
  synchronize es x y y x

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

def E (p q : F) : List Column :=
  [(0,1,2,p,0), (2,2,1,0,0), (0,1,2,0,0), (1,0,0,0,q)]

def W (c : F) : List Column :=
  [(1+c,2-c,0,0,0), (0,0,0,0,0), (0,0,0,0,0), (1,2,0,0,0)]

set_option maxHeartbeats 8000000

-- Both sides have horizontal sum zero. The column block determines all
-- four remaining fields from any one.
theorem ordered : ∀ x y p q : F,
    (paths (x,-x) (E p q)).contains (y,-y) = true ↔
      x = p ∧ q = p ∧ y = -p := by decide

theorem filter : ∀ x y X Y c : F,
    (paths (x,y) (W c)).contains (X,Y) = true ↔
      y = -x ∧ X = x+c ∧ Y = -X := by decide

theorem joined : ∀ x y p q c : F,
    (∃ z : F, (paths (x,-x) (E p q)).contains (z,-z) = true ∧
      (paths (z,-z) (W c)).contains (y,-y) = true) ↔
      x = p ∧ q = p ∧ y = -x+c := by
  intro x y p q c
  simp only [ordered, filter]
  constructor
  · rintro ⟨z,⟨r,s,t⟩,_,u,_⟩
    exact ⟨r,s,by rw [u,t,r]⟩
  · rintro ⟨r,s,t⟩
    exact ⟨-x,⟨r,s,by rw [r]⟩,trivial,t,trivial⟩

theorem negate : ∀ x y c : F, (-x+c) - (-y+c) = -(x-y) := by decide

theorem odd (x : Nat → F) (h : ∀ i, x (i+1) = -x i) (m : Nat)
    (loop : x (2*m+1) = x 0) : x 0 = 0 := by
  have even : ∀ k : Nat, x (2*k) = x 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,h,h,ih]
      exact (show ∀ a : F, -(-a) = a by decide) _
  rw [h,even] at loop
  exact (show ∀ a : F, -a = a → a = 0 by decide) _ loop

#print axioms synchronize
#print axioms close
#print axioms ordered
#print axioms filter
#print axioms joined
#print axioms negate
#print axioms odd

end PairedStripSections
