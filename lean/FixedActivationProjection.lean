import Std

namespace FixedActivationProjection

variable {D I F G U V : Type} [Zero F] [Zero G]

/-- Any two admitted local noises leave at least one common zero. -/
def Good (A : (I → F) → Prop) (B : (I → G) → Prop) : Prop :=
  ∀ a b, A a → B b → ∃ i, a i = 0 ∧ b i = 0

theorem excludesConstants (A : (I → F) → Prop) (B : (I → G) → Prop)
    (good : Good A B) (zeroA : A (fun _ => 0)) (zeroB : B (fun _ => 0)) :
    (∀ x, A (fun _ => x) → x = 0) ∧ (∀ x, B (fun _ => x) → x = 0) := by
  constructor
  · intro x hx
    obtain ⟨_, h, _⟩ := good _ _ hx zeroB
    exact h
  · intro x hx
    obtain ⟨_, _, h⟩ := good _ _ zeroA hx
    exact h

/-- A proposed dependence expresses every block as a public direction
minus an increment of the old word. Every exclusion coordinate of the
public directions is zero. The exclusions determine that increment. -/
theorem independent [Zero U] [Zero V] [Sub F]
    (A : D → (I → F) → Prop)
    (empty : ∀ d x, A d (fun _ => x) → x = 0)
    (minus : ∀ a b : F, a-b = 0 → a=b)
    (columns : U → D → F) (old : V → D → F) (pin : D → Prop)
    (inject : ∀ u, (∀ d, columns u d = 0) → u = 0)
    (free : ∀ u d, pin d → columns u d = 0)
    (detect : ∀ v, (∀ d, pin d → old v d = 0) → v = 0)
    (linear : ∀ d, old 0 d = 0)
    (u : U) (v : V) (lost : ∀ d, A d (fun _ => columns u d - old v d)) :
    u = 0 ∧ v = 0 := by
  have eq : ∀ d, columns u d = old v d := fun d => minus _ _ (empty _ _ (lost d))
  have fixed : v = 0 := detect v (fun d hd => (eq d).symm.trans (free u d hd))
  refine ⟨inject u ?_,fixed⟩
  intro d
  rw [eq, fixed, linear]

/-- Pointwise on *any* two old words, independent of the public targets. -/
theorem cover [Add F] [Add G]
    (left : ∀ x : F, x + 0 = x) (right : ∀ y : G, y + 0 = y)
    (A : D → (I → F) → Prop) (B : D → (I → G) → Prop)
    (good : ∀ d, Good (A d) (B d))
    (zeroA : ∀ d, A d (fun _ => 0)) (zeroB : ∀ d, B d (fun _ => 0))
    (x : D → F) (y : D → G) :
    (∃ (a : D → I → F) (b : D → I → G), (∀ d, A d (a d)) ∧ (∀ d, B d (b d)) ∧
      ∀ d i, ¬ (x d + a d i = 0 ∧ y d + b d i = 0)) ↔
      ∀ d, ¬ (x d = 0 ∧ y d = 0) := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩ d ⟨hx,hy⟩
    obtain ⟨i,hi,hj⟩ := good d _ _ (ha d) (hb d)
    exact h d i ⟨by rw [hi,left,hx],by rw [hj,right,hy]⟩
  · intro h
    refine ⟨fun _ _ => 0,fun _ _ => 0,zeroA,zeroB,?_⟩
    intro d i
    rw [left,right]
    exact h d

theorem activationRows (i j : Nat) (q : Nat) (p : q = 3 ∨ q = 5) :
    (if i = j then 10 else 0) % q =
      (if i = j ∧ q = 3 then 1 else 0) := by
  rcases p with rfl | rfl <;> split <;> split <;> omega

#print axioms excludesConstants
#print axioms independent
#print axioms cover
#print axioms activationRows
end FixedActivationProjection
