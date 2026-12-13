import Std.Tactic

/-!
The cube is K4,4 minus its diagonal. Equal indices denote antipodes.
A high edge joins equal source names. Color each vertex by whether
its source equals one chosen high name. A cut between two high names
mixes both shores, hits no opposite edge pair, and cuts a whole
six-cycle. The latter is impossible by simultaneous descent.
-/
namespace HallCubeSwitch

def face (a b x y : Bool) : Prop :=
  (a = x ∨ b = y) ∧ (a = y ∨ b = x)

def ring (a b c x y z : Bool) : Prop :=
  a ≠ y ∧ c ≠ y ∧ c ≠ x ∧ b ≠ x ∧ b ≠ z ∧ a ≠ z

abbrev Shore := Fin 4 → Bool

def four (a b c d : Bool) : Shore := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

abbrev hit (u v : Shore) (b : Bool) := ¬ ∀ i j, i ≠ j → u i = b → v j = b → False

instance (a b x y) : Decidable (face a b x y) := by unfold face; infer_instance
instance (a b c x y z) : Decidable (ring a b c x y z) := by unfold ring; infer_instance

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
theorem cut : ∀ a b c d x y z t : Bool,
    face a b z t → face a c y t → face a d y z →
    face b c x t → face b d x z → face c d x y →
    hit (four a b c d) (four x y z t) true →
    hit (four a b c d) (four x y z t) false →
    ring b c d y z t ∨ ring a c d x z t ∨
    ring a b d x y t ∨ ring a b c x y z := by decide

theorem allFour (s : Shore) : four (s 0) (s 1) (s 2) (s 3) = s := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

variable {W S : Type}

def constantOn (a b c d e f : W) :=
  a = b ∧ b = c ∧ c = d ∧ d = e ∧ e = f

/-- Each consecutive pair of floor edges meets at the floor.
A common floor answer is external, so it can be removed everywhere. -/
structure RingLaws (p : S → Nat) (low : S → Prop) (word : S → Fin 6 → W) : Prop where
  adjacent : ∀ x, low x → constantOn (word x 0) (word x 1) (word x 2)
                                    (word x 3) (word x 4) (word x 5)
  lose : ∀ x w, low x → (∀ i, word x i = w) →
    ∃ y, p y < p x ∧ low y

theorem noRing {p : S → Nat} {low : S → Prop} {word : S → Fin 6 → W}
    (law : RingLaws p low word) (x : S) : ¬low x := by
  suffices ∀ n y, p y ≤ n → low y → False from this _ x (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y le ok
    obtain ⟨b,c,d,e,f⟩ := law.adjacent y ok
    obtain ⟨z,lt,next⟩ := law.lose y (word y 5) ok (by
      intro i
      match i with
      | 0 => exact b.trans (c.trans (d.trans (e.trans f)))
      | 1 => exact c.trans (d.trans (e.trans f))
      | 2 => exact d.trans (e.trans f)
      | 3 => exact e.trans f
      | 4 => exact f
      | 5 => rfl)
    exact ih (p z) (by omega) z (Nat.le_refl _) next

variable [DecidableEq W]

def color (w : W) (v : Fin 4 → W) : Shore := fun i => decide (v i = w)

def avoids (l r : Shore) :=
  ¬ring (l 1) (l 2) (l 3) (r 1) (r 2) (r 3) ∧
  ¬ring (l 0) (l 2) (l 3) (r 0) (r 2) (r 3) ∧
  ¬ring (l 0) (l 1) (l 3) (r 0) (r 1) (r 3) ∧
  ¬ring (l 0) (l 1) (l 2) (r 0) (r 1) (r 2)

def faces (l r : Shore) :=
  face (l 0) (l 1) (r 2) (r 3) ∧ face (l 0) (l 2) (r 1) (r 3) ∧
  face (l 0) (l 3) (r 1) (r 2) ∧ face (l 1) (l 2) (r 0) (r 3) ∧
  face (l 1) (l 3) (r 0) (r 2) ∧ face (l 2) (l 3) (r 0) (r 1)

/-- The equalities must be witnessed along actual cube edges.
Two antipodal isolated vertices can share a minority label. -/
theorem shared (L R : Fin 4 → W) (i j k m : Fin 4)
    (ij : i ≠ j) (km : k ≠ m)
    (one : L i = R j) (two : L k = R m)
    (squares : faces (color (L i) L) (color (L i) R))
    (none : avoids (color (L i) L) (color (L i) R)) : L i = L k := by
  apply Classical.byContradiction
  intro diff
  have hitOne : hit (color (L i) L) (color (L i) R) true :=
    fun no => no i j ij (by simp [color]) (by simp [color, ← one])
  have hitTwo : hit (color (L i) L) (color (L i) R) false :=
    fun no => no k m km (by simp [color, Ne.symm diff]) (by simp [color, ← two, Ne.symm diff])
  obtain ⟨a,b,c,d,e,f⟩ := squares
  obtain ⟨u,v,w,s⟩ := none
  have step := cut _ _ _ _ _ _ _ _ a b c d e f
  rw [allFour, allFour] at step
  rcases step hitOne hitTwo with h|h|h|h
  · exact u h
  · exact v h
  · exact w h
  · exact s h

#print axioms cut
#print axioms noRing
#print axioms shared

end HallCubeSwitch
