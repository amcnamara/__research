import Std.Tactic

namespace HallSwitchedAntipode

/- A switched endpoint is marked with its disabled color, and an
ordinary enabled endpoint has no mark. Payment is shared across
a whole test row once any retained extension there is paid. -/
variable {V T C : Type}
variable (ext : T → V → Prop) (charged : T → Prop) (loses : T → C → Prop)
variable (mark : V → Option C) (high : T → Prop)

def ordinary (f : V → C) (t : T) :=
  (∀ x y, ext t x → ext t y → f x = f y) ∧
  (∀ x, ext t x → charged t → ¬loses t (f x))

def valid (t : T) :=
  (∀ x y a b, ext t x → ext t y → mark x = some a → mark y = some b → a = b) ∧
  (∀ x a, ext t x → mark x = some a → charged t → ¬loses t a)

def shared (c : C) (t : T) :=
  ∀ x y a, ext t x → ext t y → mark x = some a → mark y = none →
    ∃ z, ext t z ∧ mark z = some c

theorem replace (c : C) (t : T) (ok : valid ext charged loses mark t)
    (meet : shared ext mark c t)
    (avoid : charged t → (∀ x, ext t x → mark x = none) → ¬loses t c) :
    ordinary ext charged loses (fun x => (mark x).getD c) t := by
  have flat (x y : V) (hx : ext t x) (hy : ext t y) :
      (mark x).getD c = (mark y).getD c := by
    cases e : mark x with
    | some a =>
        cases g : mark y with
        | some b => exact ok.1 x y a b hx hy e g
        | none =>
            obtain ⟨z,hz,hc⟩ := meet x y a hx hy e g
            exact ok.1 x z a c hx hz e hc
    | none =>
        cases g : mark y with
        | none => rfl
        | some b =>
            obtain ⟨z,hz,hc⟩ := meet y x b hy hx g e
            exact ok.1 z y c b hz hy hc g
  refine ⟨flat, ?_⟩
  intro x hx charge
  change ¬loses t ((mark x).getD c)
  by_cases all : ∀ v, ext t v → mark v = none
  · rw [all x hx]
    exact avoid charge all
  · obtain ⟨v,hv,ne⟩ : ∃ v, ext t v ∧ mark v ≠ none := by
      apply Classical.byContradiction
      intro no
      exact all (fun v hv => Classical.byContradiction (fun n => no ⟨v,hv,n⟩))
    rw [flat x v hx hv]
    cases e : mark v with
    | none => exact False.elim (ne e)
    | some a => exact ok.2 v a hv e charge

theorem required (c : C)
    (rows : ∀ t, high t → valid ext charged loses mark t)
    (meets : ∀ t, high t → shared ext mark c t)
    (blocked : ¬∃ f, ∀ t, high t → ordinary ext charged loses f t) :
    ∃ t, high t ∧ charged t ∧ (∀ x, ext t x → mark x = none) ∧ loses t c := by
  apply Classical.byContradiction
  intro no
  apply blocked
  refine ⟨fun v => (mark v).getD c, fun t h => ?_⟩
  exact replace ext charged loses mark c t (rows t h) (meets t h)
    (fun p a l => no ⟨t,h,p,a,l⟩)

#print axioms replace
#print axioms required
end HallSwitchedAntipode
