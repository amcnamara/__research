/- The signed value on the source side can depend on a different
clause bit from the bit choosing the response. Both are fixed. -/
namespace BindingAProhibition

def slot (a b c on p : Bool) : Bool :=
  (a || b || (if on then p else !p)) && (a || c || !p) &&
    (!a || !p) && (!b || !p)

theorem hinge : ∀ a b c on p,
    slot a b c on p = true ↔
      (!on || a || b || c) = true ∧ p = (on && !a && !b) := by decide

variable {I B : Type}

abbrev Input (I : Type) := I → Bool

def Small (f : Input I → B) :=
  ∃ i, ∀ x y, x i = y i → f x = f y

def Rich (e : Input I → Prop) :=
  ∀ (x : Input I) (i j : I), ∃ y, y i = x i ∧ y j = x j ∧ e y

/-- This includes two independent parity classes by taking the first
part always active. In the mixed case activity means the source bit
equals the event being banned. -/
theorem harmless (f : Input I → B) (active : B → Input I → Bool)
    (dense : B → Input I → Prop)
    (hf : Small f) (ha : ∀ a, Small (active a))
    (safe : ∀ x, active (f x) x = true → ¬dense (f x) x) :
    ∀ x, Rich (dense (f x)) → active (f x) x = false := by
  intro x hy
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := ha (f x)
  obtain ⟨y,a,b,v⟩ := hy x i j
  have eq := hi y x a
  have temp := safe y
  rw [eq,hj y x b] at temp
  cases h : active (f x) x with
  | false => rfl
  | true => exact False.elim (temp h v)

#print axioms hinge
#print axioms harmless
end BindingAProhibition
