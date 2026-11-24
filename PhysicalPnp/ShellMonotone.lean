import PhysicalPnp.ShellFullEdge
import PhysicalPnp.ShellReadoutSAT
import Mathlib.Data.List.Forall2

/-! Order preservation on actual binary spellings. Within one fixed geometry
a missing port stays missing; present ports carry ordered data. Wall tags
are held fixed. A public loader with load(false) ≤ load(true) propagates a
coordinatewise increase through every time step and every fixed witness.
A pair of valid raw SAT files violates this order in a single bit. -/

namespace PhysicalPnp.ShellMonotone

open ShellSerial

/-- Compare corresponding ports of two installations of the same geometry. -/
def PortLE [LE A] : Option A→Option A→Prop
  | none,none=>True
  | some a,some b=>a≤b
  | _,_=>False

structure Ordered [Preorder A] (D : Device k A) : Prop where
  tick : ∀ tags a b x y, a≤b → (∀z,PortLE (x z) (y z)) → D.tick tags a x≤D.tick tags b y
  read : Monotone D.read

/-- The input is physically represented as one rising binary rail at each
raw data site. Framing symbols are fixed when comparing equal input lengths. -/
def OneRail [LE A] (D : Device k A) : Prop :=
  ∀ tags,D.load tags (.bit false)≤D.load tags (.bit true)

def WordLE (x y : Word) : Prop := List.Forall₂ (·≤·) x y

theorem word_refl (x : Word) : WordLE x x := List.forall₂_refl x

theorem word_length {x y : Word} (le : WordLE x y) : x.length=y.length := le.length_eq

private theorem append_rel {R : A→B→Prop} {x y a b} (front : List.Forall₂ R x y)
    (back : List.Forall₂ R a b) : List.Forall₂ R (x++a) (y++b) := by
  induction front with
  | nil=>exact back
  | cons first _ ih=>exact .cons first ih

theorem rise (before after : Word) : WordLE (before++false::after) (before++true::after) :=
  append_rel (word_refl before) (.cons (Bool.false_le true) (word_refl after))

def MarkLE : Mark→Mark→Prop
  | .bit a,.bit b=>a≤b
  | .blank,.blank|.delimiter,.delimiter=>True
  | _,_=>False

theorem composed (public : WordLE x y) (privateBits : WordLE w v) :
    List.Forall₂ MarkLE (marks x w) (marks y v) := by
  have bits {f g : Word} (h : WordLE f g) : List.Forall₂ MarkLE (f.map Mark.bit) (g.map Mark.bit) := by
    induction h with
    | nil => exact .nil
    | cons first _ ih => exact .cons first ih
  exact append_rel (append_rel (bits public) (.cons trivial .nil)) (bits privateBits)

private theorem lookup {R : A→B→Prop} {x : List A} {y : List B} (rel : List.Forall₂ R x y)
    (a : A) (b : B) (blank : R a b) (i : ℕ) : R (x[i]?.getD a) (y[i]?.getD b) := by
  induction rel generalizing i with
  | nil => exact blank
  | cons first rest ih => cases i with
    | zero => exact first
    | succ i => exact ih i

theorem layout_order (public : WordLE x y) (privateBits : WordLE w v) (i : ℤ) :
    MarkLE (layout x w i) (layout y v i) := by
  by_cases neg : i<0
  · simp [layout,neg,MarkLE]
  · simp only [layout,neg,if_false]
    exact lookup (composed public privateBits) Mark.blank Mark.blank trivial i.toNat

theorem load_order [Preorder A] (D : Device (d+1) A) (rail : OneRail D)
    (public : WordLE x y) (privateBits : WordLE w v) (p : Site (d+1) m) :
    load D x w p≤load D y v p := by
  have bits (tags) (a b : Bool) (h : a≤b) : D.load tags (.bit a)≤D.load tags (.bit b) := by
    cases a <;> cases b <;> first | exact le_refl _ | exact rail _ | exact False.elim (Bool.noConfusion (Bool.le_iff_imp.mp h rfl))
  have transform (tags) (a b : Mark) (h : MarkLE a b) : D.load tags a≤D.load tags b := by
    cases a <;> cases b <;> first | exact le_refl _ | exact bits _ _ _ h | exact False.elim h
  unfold load
  split <;> first | exact le_rfl | exact transform _ _ _ (layout_order public privateBits _)

theorem next_order [Preorder A] (D : Device k A) (ord : Ordered D)
    {r s : Site k m→A} (h : ∀p,r p≤s p) (p : Site k m) : next D r p≤next D s p := by
  apply ord.tick _ _ _ _ _ (h p)
  intro z
  cases there : neighbor p z with
  | none => trivial
  | some q => exact h q

theorem timeline_order [Preorder A] (D : Device k A) (ord : Ordered D)
    {r s : Site k m→A} (h : ∀p,r p≤s p) (t : ℕ) :
    ∀p,timeline D r t p≤timeline D s t p := by
  induction t with
  | zero => exact h
  | succ _ ih => exact next_order D ord ih

theorem answer_order [Preorder A] (D : Device (d+1) A) (ord : Ordered D) (rail : OneRail D)
    (public : WordLE x y) (privateBits : WordLE w v) (m t : ℕ) :
    answer D m t x w≤answer D m t y v :=
  ord.read (timeline_order D ord (load_order D rail public privateBits) t (origin d m))

def Upward (L : Language) : Prop := ∀ ⦃x y⦄, WordLE x y→ L x≤L y

/-- The resource schedules can be arbitrary functions of the public length. -/
theorem decision_upward [Preorder A] (D : Device (d+1) A) (ord : Ordered D) (rail : OneRail D)
    (size ticks : ℕ→ℕ) (L : Language)
    (works : ∀x,answer D (size x.length) (ticks x.length) x []=L x) : Upward L := by
  intro x y rel
  rw [←works x,←works y,word_length rel]
  exact answer_order D ord rail rel (word_refl []) _ _

/-- The same witness can be reused after any coordinatewise rise in the
public word, as its allowed length depends only on the public length. -/
theorem verification_upward [Preorder A] (D : Device (d+1) A) (ord : Ordered D) (rail : OneRail D)
    (size ticks bound : ℕ→ℕ) (L : Language)
    (works : ∀x,L x=true ↔ ∃w : Word,w.length≤bound x.length ∧
      answer D (size x.length) (ticks x.length) x w=true) : Upward L := by
  intro x y rel
  apply Bool.le_iff_imp.mpr
  intro yes
  obtain ⟨w,h,accepted⟩ := (works x).mp yes
  rw [word_length rel] at h accepted
  exact (works y).mpr ⟨w,h,Bool.le_iff_imp.mp (answer_order D ord rail rel (word_refl w) _ _) accepted⟩

/-- Both files are the repository serializer's literal eleven-bit spellings:
the first unit fixes variable 0 false and the second unit supplies its sign. -/
def exampleWord (last : Bool) : Word :=
  ShellReadout.Raw.word (fun _ : Fin 0=>false) false last

open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF
open private tailRows from PhysicalPnp.QuantumSearchDecisionBits

theorem spelling (last : Bool) :
    exampleWord last=[true,true,false,false,false,true,true,last,false,false,false] := by
  change QuantumSearchDecisionRaw.raw _ last=_
  rw [QuantumSearchDecisionBits.front]
  simp [tailRows,emitFormula,emitLiteral,frame]

theorem valid (last : Bool) : (HistoryCNF.parse (exampleWord last)).isSome=true :=
  ShellReadout.Raw.parses _ _ _

theorem examples_ordered : WordLE (exampleWord false) (exampleWord true) := by
  rw [spelling,spelling]
  exact rise [true,true,false,false,false,true,true] [false,false,false]

theorem opposing : HistoryCNF.binarySATLanguage (exampleWord false)=true ∧
    HistoryCNF.binarySATLanguage (exampleWord true)=false :=
  ⟨ShellReadout.Raw.verdict _ _ _,ShellReadout.Raw.verdict _ _ _⟩

theorem sat_not_upward : ¬Upward HistoryCNF.binarySATLanguage := by
  intro h
  exact Bool.noConfusion (Bool.le_iff_imp.mp (h examples_ordered) opposing.1 |>.symm.trans opposing.2)

theorem no_decider [Preorder A] (D : Device (d+1) A) (ord : Ordered D) (rail : OneRail D)
    (size ticks : ℕ→ℕ) :
    ¬∀x,answer D (size x.length) (ticks x.length) x []=HistoryCNF.binarySATLanguage x :=
  fun works=>sat_not_upward (decision_upward D ord rail size ticks _ works)

theorem no_verifier [Preorder A] (D : Device (d+1) A) (ord : Ordered D) (rail : OneRail D)
    (size ticks bound : ℕ→ℕ) :
    ¬∀x,HistoryCNF.binarySATLanguage x=true ↔ ∃w : Word,w.length≤bound x.length ∧
      answer D (size x.length) (ticks x.length) x w=true :=
  fun works=>sat_not_upward (verification_upward D ord rail size ticks bound _ works)

end PhysicalPnp.ShellMonotone
