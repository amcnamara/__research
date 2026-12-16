import TheSupportersOfTheRemainingOutput

/-!
Binary networks with signed inputs and unrestricted reuse. The cost counts every
paid name, once, including any untrimmed side gates. A name may occur at both
ports of the same parent. The two outputs of a network may also coincide.
-/

namespace CompactFusion.Budget

open ProofTree

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Pin (n : ℕ) := Option (Fin n) × Bool

variable {n : ℕ}

def test : Pin n → Word n → Prop
  | (none, b), _ => b = true
  | (some i, b), x => x i = b

/-- A depth is an upper bound, zero at sources and increasing along every
edge. No designation of outputs or of a promise is built into a network. -/
structure Net (n : ℕ) where
  I : Type
  finite : Fintype I
  G : DAG I (Word n)
  signed : ∀ i, G.node i = .source →
    G.depth i = 0 ∧ ∃ p : Pin n, ∀ x, G.val i x ↔ test p x

attribute [instance] Net.finite

def charge {I : Type} : Bool → Node I → ℕ
  | false, .meet .. => 1
  | true,  .join .. => 1
  | _, _ => 0

namespace Net

variable (C : Net n)

def ands : ℕ := ∑ i, charge false (C.G.node i)
def ors : ℕ := ∑ i, charge true (C.G.node i)
def size : ℕ := C.ands + C.ors

def Fits (a o d : ℕ) (g : C.I) : Prop :=
  C.ands ≤ a ∧ C.ors ≤ o ∧ C.G.depth g ≤ d

/-- Exact set of names reached from one output with a single switch per OR. -/
inductive Visits (g : C.I) (takeLeft : C.I → Bool) : C.I → Prop
  | root : Visits g takeLeft g
  | both₁ {i a b} : Visits g takeLeft i → C.G.node i = .meet a b → Visits g takeLeft a
  | both₂ {i a b} : Visits g takeLeft i → C.G.node i = .meet a b → Visits g takeLeft b
  | left {i a b} : Visits g takeLeft i → C.G.node i = .join a b → takeLeft i = true →
      Visits g takeLeft a
  | right {i a b} : Visits g takeLeft i → C.G.node i = .join a b → takeLeft i = false →
      Visits g takeLeft b

def Supported (H : Word n → Prop) (g : C.I) (x : Word n) : Prop :=
  ∃ takeLeft, ∀ i, C.Visits g takeLeft i → C.G.val i x ∧ somewhere H (C.G.val i)

theorem supported_iff (H : Word n → Prop) (g : C.I) (x : Word n) :
    C.Supported H g x ↔ Live C.G H g x := by
  classical
  constructor
  · rintro ⟨p, ok⟩
    suffices aux : ∀ k i, C.G.depth i < k → C.Visits g p i → Live C.G H i x from
      aux _ g (Nat.lt_succ_self _) .root
    intro k
    induction k with
    | zero => intro i d; omega
    | succ k ih =>
      intro i d r
      obtain ⟨hit, h⟩ := ok i r
      cases op : C.G.node i with
      | source => exact .source op hit h
      | meet a b =>
        obtain ⟨da,db,_⟩ := C.G.andGate op
        exact .meet op h (ih a (by omega) (.both₁ r op)) (ih b (by omega) (.both₂ r op))
      | join a b =>
        obtain ⟨da,db,_⟩ := C.G.orGate op
        cases e : p i with
        | true => exact .fst op h (ih a (by omega) (.left r op e))
        | false => exact .snd op h (ih b (by omega) (.right r op e))
  intro root
  let p : C.I → Bool := fun i =>
    decide (∃ a b, C.G.node i = .join a b ∧ Live C.G H a x)
  have switch : ∀ i a b, C.G.node i = .join a b → (p i = true ↔ Live C.G H a x) := by
    intro i a b op
    simp [p, op]
  have every : ∀ i, C.Visits g p i → Live C.G H i x := by
    intro i h
    induction h with
    | root => exact root
    | both₁ _ op ih => exact ((cert_and op).mp ih).2.1
    | both₂ _ op ih => exact ((cert_and op).mp ih).2.2
    | left _ op e _ => exact (switch _ _ _ op).mp e
    | right _ op e ih =>
      exact ((cert_or op).mp ih).2.resolve_left (fun h =>
        Bool.false_ne_true (e.symm.trans ((switch _ _ _ op).mpr h)))
  exact ⟨p,fun i r => ⟨(every i r).value, (every i r).kept⟩⟩

def Cover (X : Word n → Prop) (g : C.I) := ∀ x, X x → C.G.val g x
def Reject (Y : Word n → Prop) (g : C.I) := ∀ x, Y x → ¬ C.G.val g x
def Blocks (X Y : Word n → Prop) (g : C.I) := ∀ x, X x → ¬ C.Supported Y g x

theorem dead_blocks {g : C.I} {Y : Word n → Prop} (X : Word n → Prop)
    (h : C.Reject Y g) : C.Blocks X Y g := by
  intro x _ a
  obtain ⟨y,hy,v⟩ := ((C.supported_iff Y g x).mp a).kept
  exact h y hy v

#print axioms supported_iff

end Net

end CompactFusion.Budget
