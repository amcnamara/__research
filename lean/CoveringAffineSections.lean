/-!
For one variable with a single affine guard, two sections cover all feasible
points. A different valid restriction can be pushed through that pair unless
one old section and the new restriction are mutually transverse. The latter
case uses ChoosingAffineRetractions.exchange and slice.
-/
namespace CoveringAffineSections

variable {P : Type}

def child (Y : P → Prop) (h : P → Bool) (x : P) := Y x ∧ h x = false

structure Move (Y : P → Prop) (u : P → P) (g : P → Bool) : Prop where
  flip : ∀ x, g (u x) = !g x
  good : ∀ x, Y x → g x = true → Y (u x)

structure Pair (Y : P → Prop) (u : P → P) (g : Bool → P → Bool) : Prop where
  step : ∀ i, Move Y u (g i)
  cover : ∀ x, Y x → ∃ i, g i x = false

def along (u v : P → P) (s : Bool) (x : P) := if s then v (u x) else u x

/-- The projected direction still changes the test. It stays inside its
ambient hyperplane, even on points that do not solve the equations. -/
theorem projected {Y : P → Prop} {u v : P → P} {g h : P → Bool} {s t : Bool}
    (a : Move Y u g) (b : Move Y v h)
    (hv : ∀ x, h (u x) = (h x ^^ s)) (gu : ∀ x, g (v x) = (g x ^^ t))
    (avoid : s = true → t = false) :
    (∀ x, h (along u v s x) = h x) ∧ Move (child Y h) (along u v s) g := by
  cases s with
  | false =>
    have stay : ∀ x, h (u x) = h x := by
      intro x
      rw [hv]
      cases h x <;> rfl
    refine ⟨stay, a.flip, ?_⟩
    intro x hx hg
    exact ⟨a.good x hx.1 hg, (stay x).trans hx.2⟩
  | true =>
    have ht : t = false := avoid rfl
    subst t
    have stay (x : P) : h (v (u x)) = h x := by
      rw [b.flip, hv]
      cases h x <;> rfl
    refine ⟨stay, ?_, ?_⟩
    · intro x
      change g (v (u x)) = !g x
      rw [gu,a.flip]
      cases g x <;> rfl
    · intro x hx hg
      have hu : h (u x) = true := by rw [hv,hx.2]; rfl
      exact ⟨b.good _ (a.good x hx.1 hg) hu, (stay x).trans hx.2⟩

/-- The new first pair has one common direction. For each old branch a
single projected move gives its intersection with the new restriction. -/
theorem push_pair {Y : P → Prop} {u v : P → P} {g : Bool → P → Bool}
    {h : P → Bool} {s : Bool} {t : Bool → Bool}
    (a : Pair Y u g) (b : Move Y v h)
    (hv : ∀ x, h (u x) = (h x ^^ s))
    (gu : ∀ i x, g i (v x) = (g i x ^^ t i))
    (avoid : ∀ i, s = true → t i = false) :
    Pair (child Y h) (along u v s) g ∧
      ∀ i, Move (child Y (g i)) (along v u (t i)) h := by
  refine ⟨⟨fun i => (projected (a.step i) b hv (gu i) (avoid i)).2,
    fun x hx => a.cover x hx.1⟩, ?_⟩
  intro i
  apply (projected b (a.step i) (gu i) hv ?_).2
  intro ht
  cases hs : s with
  | false => rfl
  | true => exact Bool.noConfusion (ht.symm.trans (avoid i hs))

/-- On affine isomorphism classes, each section pair has one child class.
The two children are identified by projection along their common direction. -/
def depth {S : Type} (small : S → Prop) (pair : S → S → Prop) : Nat → S → Prop
  | 0 => small
  | k+1 => fun p => ∃ q, pair p q ∧ depth small pair k q

theorem inherited {S : Type} (small : S → Prop) (pair move : S → S → Prop)
    (terminal : ∀ x y, small x → move x y → False)
    (diamond : ∀ x y z, pair x y → move x z →
      z = y ∨ ∃ w, pair z w ∧ move y w) (k : Nat) :
    ∀ x z, depth small pair (k+1) x → move x z → depth small pair k z := by
  induction k with
  | zero =>
    intro x z hx step
    obtain ⟨y,branch,base⟩ := hx
    rcases diamond x y z branch step with eq | ⟨w,_,nextStep⟩
    · exact eq.symm ▸ base
    · exact False.elim (terminal y w base nextStep)
  | succ k ih =>
    intro x z hx step
    obtain ⟨y,branch,tail⟩ := hx
    rcases diamond x y z branch step with eq | ⟨w,next,orth⟩
    · exact eq.symm ▸ tail
    · exact ⟨w,next,ih y w tail orth⟩

#print axioms projected
#print axioms push_pair
#print axioms inherited

end CoveringAffineSections
