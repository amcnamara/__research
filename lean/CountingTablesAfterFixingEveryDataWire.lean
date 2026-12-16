import CompactFusionMasks
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
When every data bit is fixed, a gate with one fixed operand passes a
constant or copies its other child. There are three possibilities per
input of a remaining binary gate, even along an arbitrarily shared DAG.
-/

namespace CompactFusion.DataWires

open Fintype
open scoped Classical

variable {I X Y : Type*} (D : DAG I (X × Y))

abbrev Gate := {g // D.node g ≠ .source}

def child (g : I) (b : Bool) : I :=
  match D.node g with
  | .source => g
  | .meet j k | .join j k => if b then k else j

/-- Mark the data sources and close under gates with both inputs marked. -/
structure Split where
  data : I → Prop
  both (g : I) : D.node g ≠ .source →
    (data g ↔ data (child D g false) ∧ data (child D g true))
  dataSource (g : I) : D.node g = .source → data g →
    ∀ x y z, D.val g (x, y) ↔ D.val g (x, z)
  ctrlSource (g : I) : D.node g = .source → ¬ data g →
    ∀ x z y, D.val g (x, y) ↔ D.val g (z, y)

variable {D} (S : Split D)

def Two (g : I) := D.node g ≠ .source ∧ ∀ b, ¬ S.data (child D g b)
abbrev Core := {g // Two S g}

theorem fixed (g : I) (hd : S.data g) (x : X) (y z : Y) :
    D.val g (x, y) ↔ D.val g (x, z) := by
  suffices aux : ∀ n a, D.depth a < n → S.data a →
      (D.val a (x, y) ↔ D.val a (x, z)) from
    aux _ g (Nat.lt_succ_self _) hd
  intro n
  induction n with
  | zero => intro a h; omega
  | succ n ih =>
    intro a lim da
    cases op : D.node a with
    | source => exact S.dataSource a op da x y z
    | meet j k =>
      have p := (S.both a (by simp [op])).mp da
      simp [child, op] at p
      obtain ⟨lj, lk, gate⟩ := D.andGate op
      rw [gate, gate, ih j (by omega) p.1, ih k (by omega) p.2]
    | join j k =>
      have p := (S.both a (by simp [op])).mp da
      simp [child, op] at p
      obtain ⟨lj, lk, gate⟩ := D.orGate op
      rw [gate, gate, ih j (by omega) p.1, ih k (by omega) p.2]

def SameTo (a : I) (x z : X) (y : Y) : Prop :=
  ∀ j, Two S j → D.depth j ≤ D.depth a → (D.val j (x, y) ↔ D.val j (z, y))

abbrev State := Option Bool

def read : State → Prop → Prop
  | none, q => q
  | some b, _ => b = true

theorem read_control (t : Bool) (u : State) (p q : Prop) :
    (if t then p ∨ read u q else p ∧ read u q) ↔
      read (if p ↔ t = true then some t else u) q := by
  cases t <;> by_cases hp : p <;> simp [hp, read]

/-- The code for a slot is independent of the control word `y`.
When the gate itself is binary we may use the depth premise directly. -/
theorem slot (defaultY : Y) (g : I) :
    ∃ m : X → State, ∀ x z y, m x = m z → SameTo S g x z y →
      (D.val g (x, y) ↔ D.val g (z, y)) := by
  suffices aux : ∀ n a, D.depth a < n →
      ∃ (m : X → State) (base : X → Y → Prop),
        (∀ x y, D.val a (x, y) ↔ read (m x) (base x y)) ∧
        (∀ x z y, SameTo S a x z y → (base x y ↔ base z y)) by
    obtain ⟨m, base, eval, stable⟩ := aux _ g (Nat.lt_succ_self _)
    refine ⟨m, ?_⟩
    intro x z y eq same
    rw [eval, eval, eq, stable x z y same]
  intro n
  induction n with
  | zero => intro a h; omega
  | succ n ih =>
    intro a lim
    by_cases da : S.data a
    · refine ⟨fun x => some (decide (D.val a (x, defaultY))), fun _ _ => False, ?_,
        fun _ _ _ _ => Iff.rfl⟩
      intro x y
      rw [fixed S a da x y defaultY]
      simp [read]
    by_cases binary : Two S a
    · exact ⟨fun _ => none, fun x y => D.val a (x, y), fun _ _ => Iff.rfl,
        fun _ _ _ h => h a binary le_rfl⟩
    by_cases source : D.node a = .source
    · exact ⟨fun _ => none, fun x y => D.val a (x, y), fun _ _ => Iff.rfl,
        fun x z y _ => S.ctrlSource a source da x z y⟩
    have leftOrRight : S.data (child D a false) ∨ S.data (child D a true) := by
      by_contra bad
      exact binary ⟨source, fun b => by cases b <;> tauto⟩
    have dataAndOther : ∃ (j k : I) (t : Bool), D.depth k < D.depth a ∧ S.data j ∧
        ∀ w, D.val a w ↔ if t then D.val j w ∨ D.val k w else D.val j w ∧ D.val k w := by
      cases rule : D.node a with
      | source => contradiction
      | meet j k =>
        obtain ⟨lj, lk, gate⟩ := D.andGate rule
        simp only [child, rule, Bool.false_eq_true, ↓reduceIte] at leftOrRight
        rcases leftOrRight with dj | dk
        · exact ⟨j, k, false, lk, dj, gate⟩
        · exact ⟨k, j, false, lj, dk, fun w => (gate w).trans and_comm⟩
      | join j k =>
        obtain ⟨lj, lk, gate⟩ := D.orGate rule
        simp only [child, rule, Bool.false_eq_true, ↓reduceIte] at leftOrRight
        rcases leftOrRight with dj | dk
        · exact ⟨j, k, true, lk, dj, gate⟩
        · exact ⟨k, j, true, lj, dk, fun w => (gate w).trans or_comm⟩
    obtain ⟨j, k, t, lk, dj, op⟩ := dataAndOther
    obtain ⟨m, base, eval, stable⟩ := ih k (by omega)
    refine ⟨fun x => if D.val j (x, defaultY) ↔ t = true then some t else m x, base, ?_, ?_⟩
    · intro x y
      rw [op, eval, fixed S j dj x y defaultY]
      exact read_control _ _ _ _
    · intro x z y same
      exact stable x z y fun l e le => same l e (le.trans lk.le)

abbrev Ports := Option (Core S × Bool)

/-- One ternary symbol per child of each remaining binary gate, plus
one for the output. Other copies of the same wire incur no new test. -/
theorem bound [Fintype I] (defaultY : Y) (out : I) {W : Type*} [Fintype W]
    (rows : W → X) (separate : Function.Injective fun w y => D.val out (rows w, y)) :
    card W ≤ 3 ^ (2 * card (Core S) + 1) := by
  choose m h using slot S defaultY
  let idx : Ports S → I
    | none => out
    | some (a, b) => child D a.val b
  let code : W → Ports S → State := fun w port => m (idx port) (rows w)
  have inj : Function.Injective code := by
    intro u v equ
    have same : ∀ n g, D.depth g < n → Two S g → ∀ y,
        D.val g (rows u, y) ↔ D.val g (rows v, y) := by
      intro n
      induction n with
      | zero => intro g hdepth; omega
      | succ n ih =>
        intro g lim core y
        have inputs : ∀ b, D.depth (child D g b) < D.depth g →
            (D.val (child D g b) (rows u, y) ↔ D.val (child D g b) (rows v, y)) := by
          intro b dep
          apply h
          · exact congrFun equ (some (⟨g, core⟩, b))
          · intro a ha la
            exact ih a (by omega) ha y
        cases op : D.node g with
        | source => exact False.elim (core.1 op)
        | meet j k =>
          simp [child, op] at inputs
          obtain ⟨lj, lk, val⟩ := D.andGate op
          exact (val _).trans ((and_congr (inputs.1 lj) (inputs.2 lk)).trans (val _).symm)
        | join j k =>
          simp [child, op] at inputs
          obtain ⟨lj, lk, val⟩ := D.orGate op
          exact (val _).trans ((or_congr (inputs.1 lj) (inputs.2 lk)).trans (val _).symm)
    apply separate
    funext y
    apply propext
    exact h out _ _ y (congrFun equ none) fun a ha _ => same _ a (Nat.lt_succ_self _) ha y
  have cap := card_le_of_injective code inj
  simpa [Ports, State, card_fun, card_option, card_prod, Nat.mul_comm] using cap

abbrev Wire (D : DAG I (X × Y)) := Gate D × Bool
def atWire (w : Wire D) := child D w.1.val w.2
abbrev DataLiteral := {w : Wire D // S.data (atWire w) ∧ D.node (atWire w) = .source}
abbrev DataGate := {g : Gate D // S.data g.val}
abbrev DataWire := {w : Wire D // S.data (atWire w)}

/-- Use one outgoing wire for each pure internal name. -/
theorem used [Fintype I] (live : ∀ a : DataGate S, ∃ w : Wire D, atWire w = a.val.val) :
    card (DataLiteral S) + card (DataGate S) ≤ card (DataWire S) := by
  choose w pick using live
  let f : DataLiteral S ⊕ DataGate S → DataWire S
    | .inl u => ⟨u.val, u.property.1⟩
    | .inr a => ⟨w a, by rw [pick]; exact a.property⟩
  have disjoint (u : DataLiteral S) (a : DataGate S) : u.val ≠ w a := by
    intro eq
    have h := u.property.2
    rw [eq, pick] at h
    exact a.val.property h
  have inj : Function.Injective f := by
    rintro (u|a) (v|b) he
    · have hu := congrArg (fun p : DataWire S => p.val) he
      change u.val = v.val at hu
      exact congrArg Sum.inl (Subtype.ext hu)
    · exact False.elim (disjoint u b (congrArg Subtype.val he))
    · exact False.elim (disjoint v a (congrArg Subtype.val he.symm))
    · have hw : w a = w b := congrArg Subtype.val he
      apply congrArg Sum.inr
      apply Subtype.ext
      exact Subtype.ext ((pick a).symm.trans ((congrArg atWire hw).trans (pick b)))
  simpa [card_sum] using card_le_of_injective f inj

/-- The first pure slot, or the unique pure slot, gets its gate. A second
pure slot gets the extra copy of the gate available precisely in this case. -/
noncomputable def position (w : DataWire S) : Gate D ⊕ DataGate S :=
  if h : S.data w.val.1.val ∧ w.val.2 = true then .inr ⟨w.val.1, h.1⟩
  else .inl w.val.1

theorem inject : Function.Injective (position S) := by
  rintro ⟨⟨g, b⟩, p⟩ ⟨⟨a, c⟩, q⟩ eq
  have same : g = a := by
    let f : Gate D ⊕ DataGate S → Gate D := Sum.elim id Subtype.val
    have erase (w : DataWire S) : f (position S w) = w.val.1 := by
      unfold position
      split <;> rfl
    exact (erase _).symm.trans ((congrArg f eq).trans (erase _))
  subst a
  apply Subtype.ext
  change S.data (child D g.val b) at p
  change S.data (child D g.val c) at q
  by_cases he : b = c
  · exact congrArg (fun r => (g, r)) he
  have hd : S.data g.val := by
    apply (S.both g.val g.property).mpr
    cases b <;> cases c <;> tauto
  cases b <;> cases c <;> simp_all [position]

theorem wires [Fintype I] (live : ∀ a : DataGate S, ∃ w : Wire D, atWire w = a.val.val) :
    card (DataLiteral S) + card (Core S) ≤ card (Gate D) := by
  let put (g : Core S) : Gate D ⊕ DataGate S := .inl ⟨g.val, g.property.1⟩
  have separate (g : Core S) (w : DataWire S) : put g ≠ position S w := by
    unfold position put
    split
    · exact Sum.inl_ne_inr
    · intro e
      have eq : g.val = w.val.1.val := congrArg Subtype.val (Sum.inl.inj e)
      apply g.property.2 w.val.2
      rw [eq]
      exact w.property
  have inj : Function.Injective (Sum.elim put (position S)) := by
    rintro (g|u) (h|w) he
    · change put g = put h at he
      have hv := congrArg (fun p : Gate D => p.val) (Sum.inl.inj he)
      change g.val = h.val at hv
      exact congrArg Sum.inl (Subtype.ext hv)
    · exact False.elim (separate g w he)
    · exact False.elim (separate h u he.symm)
    · exact congrArg Sum.inr (inject S he)
  have h := card_le_of_injective _ inj
  rw [card_sum, card_sum] at h
  have h' := used S live
  omega

theorem count [Fintype I] (live : ∀ a : DataGate S, ∃ w : Wire D, atWire w = a.val.val)
    (defaultY : Y) (out : I) {W : Type*} [Fintype W] (rows : W → X)
    (separate : Function.Injective fun w y => D.val out (rows w, y)) :
    card W ≤ 3 ^ (2 * (card (Gate D) - card (DataLiteral S)) + 1) := by
  have hw := wires S live
  apply (bound S defaultY out rows separate).trans
  exact Nat.pow_le_pow_right (by decide) (by omega)

end CompactFusion.DataWires

#print axioms CompactFusion.DataWires.count
