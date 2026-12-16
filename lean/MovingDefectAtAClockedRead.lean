import Std.Tactic

/-!
One odd check may be wrong. A line looks only at a small set of
edge bits. Change the exceptional vertex while keeping those bits
fixed, before applying the inference at this line.

The giant-component bounds and the dependency count in the virtual
execution of the machine are shown separately.
-/

namespace ClockedReads

variable {V E : Type}

inductive Trail (edge : V → V → E → Prop) (seen : E → Prop) : V → V → Prop where
  | nil (v : V) : Trail edge seen v v
  | next {v w u : V} {e : E} : edge v w e → ¬seen e →
      Trail edge seen w u → Trail edge seen v u

structure Graph (V E : Type) where
  edge : V → V → E → Prop
  small : (E → Prop) → Prop
  component : (E → Prop) → V → Prop
  point : ∀ s, small s → ∃ v, component s v
  nested : ∀ {s t}, small s → small t → (∀ e, s e → t e) →
    ∀ {v}, component t v → component s v
  path : ∀ {s t}, small s → small t → (∀ e, s e → t e) →
    ∀ {v w}, component s v → component t w → Trail edge s v w
  -- A valuation has exactly one unsatisfied check.
  except : (E → Bool) → V → Prop
  seed : ∀ v, ∃ x, except x v
  slide : ∀ {v w e x}, edge v w e → except x v →
    ∃ y, except y w ∧ ∀ f, f ≠ e → y f = x f

variable (G : Graph V E)

theorem move {s : E → Prop} {v w : V} (p : Trail G.edge s v w)
    {x} (hx : G.except x v) :
    ∃ y, G.except y w ∧ ∀ e, s e → y e = x e := by
  induction p generalizing x with
  | nil => exact ⟨_, hx, fun _ _ => rfl⟩
  | @next v v' u e step unseen _ ih =>
    obtain ⟨z, hz, agree⟩ := G.slide step hx
    obtain ⟨y, hy, agree'⟩ := ih hz
    refine ⟨y, hy, fun f hf => (agree' f hf).trans (agree f ?_)⟩
    exact fun eq => unseen (eq ▸ hf)

structure Attempt (G : Graph V E) where
  last : Nat
  line : Nat → (E → Bool) → Prop
  deps : Nat → E → Prop
  together : Nat → E → Prop
  uses : Nat → Nat → Prop
  budget : ∀ i, i ≤ last → G.small (deps i) ∧ G.small (together i)
  incl : ∀ i, i ≤ last → ∀ e, deps i e → together i e
  parent : ∀ i j, i ≤ last → uses i j →
    j < i ∧ (∀ e, deps j e → together i e)
  local_line : ∀ i x y, i ≤ last → (∀ e, deps i e → y e = x e) →
    line i y → line i x
  target : ∀ x, ¬line last x

def passes (A : Attempt G) :=
  ∀ i, i ≤ A.last → ∀ x v, G.except x v → G.component (A.together i) v →
    (∀ j, A.uses i j → A.line j x) → A.line i x

theorem noCommonProof (A : Attempt G) : ¬passes G A := by
  intro ok
  have all : ∀ i, i ≤ A.last → ∀ x v, G.except x v →
      G.component (A.deps i) v → A.line i x := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro le x v hx hv
      obtain ⟨di, ti⟩ := A.budget i le
      obtain ⟨w, hw⟩ := G.point _ ti
      obtain ⟨y, hy, same⟩ := move G (G.path di ti (A.incl i le) hv hw) hx
      apply A.local_line i x y le same
      apply ok i le y w hy hw
      intro j used
      obtain ⟨lt, inc⟩ := A.parent i j le used
      have jl : j ≤ A.last := by omega
      have dj := (A.budget j jl).1
      -- Extend/restrict without assuming a global satisfying valuation.
      have nested : G.component (A.deps j) w := by
        exact G.nested dj ti inc hw
      exact ih j lt jl y w hy nested
  obtain ⟨v, hv⟩ := G.point _ (A.budget _ (Nat.le_refl A.last)).1
  obtain ⟨x, hx⟩ := G.seed v
  exact A.target x (all _ (Nat.le_refl A.last) x v hx hv)

end ClockedReads

#print axioms ClockedReads.move
#print axioms ClockedReads.noCommonProof
