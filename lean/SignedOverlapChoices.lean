import Std

/-! Local facts used in parsimonious contraction of two signed exact-one triples. -/
namespace SignedOverlapChoices

inductive Choice where
  | left | middle | right
  deriving DecidableEq

def exact : Bool → Bool → Bool → Bool
  | true, false, false | false, true, false | false, false, true => true
  | _, _, _ => false

def choose (a b : Bool) : Choice :=
  if a then .left else if b then .middle else .right

def oneHot : Choice → Bool × Bool × Bool
  | .left => (true, false, false)
  | .middle => (false, true, false)
  | .right => (false, false, true)

theorem recoverFirst (a b c : Bool) (h : exact a b c = true) :
    (a, b, c) = oneHot (choose a b) := by
  cases a <;> cases b <;> cases c <;> simp_all [exact, oneHot, choose]

theorem uniqueLast (a b c d : Bool) (h : exact a b c = true)
    (h' : exact a b d = true) : c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [exact]

structure Word where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def allowed (flipA flipB : Bool) (w : Word) : Prop :=
  exact w.a w.b w.c = true ∧ exact (w.a ^^ flipA) (w.b ^^ flipB) w.d = true

/-- The selected first-row incidence identifies the full word, under any relative signs. -/
theorem signedPairInjective (flipA flipB : Bool) (u v : Word)
    (hu : allowed flipA flipB u) (hv : allowed flipA flipB v)
    (same : choose u.a u.b = choose v.a v.b) : u = v := by
  obtain ⟨a, b, c, d⟩ := u
  obtain ⟨a', b', c', d'⟩ := v
  have hfirst := (recoverFirst _ _ _ hu.1).trans
    ((congrArg oneHot same).trans (recoverFirst _ _ _ hv.1).symm)
  change (a, b, c) = (a', b', c') at hfirst
  simp only [Prod.mk.injEq] at hfirst
  obtain ⟨rfl, rfl, rfl⟩ := hfirst
  have hlast : d = d' := uniqueLast _ _ _ _ hu.2 hv.2
  cases hlast
  rfl

inductive Readout where
  | fixed (bit : Bool)
  | port (choice : Choice) (flip : Bool)

def read : Readout → Choice → Bool
  | .fixed bit, _ => bit
  | .port c f, s => decide (s = c) ^^ f

def classify : Bool → Bool → Bool → Readout
  | false, false, false => .fixed false
  | true, true, true => .fixed true
  | true, false, false => .port .left false
  | false, true, false => .port .middle false
  | false, false, true => .port .right false
  | false, true, true => .port .left true
  | true, false, true => .port .middle true
  | true, true, false => .port .right true

/-- Every physical column on three possible states has an exact signed one-port readout. -/
theorem recoverPhysical {α : Type} (w : Choice → α → Bool) (j : α) (s : Choice) :
    read (classify (w .left j) (w .middle j) (w .right j)) s = w s j := by
  cases s <;> cases h₁ : w .left j <;> cases h₂ : w .middle j <;> cases h₃ : w .right j <;>
    simp [h₁, h₂, h₃, classify, read]

end SignedOverlapChoices
