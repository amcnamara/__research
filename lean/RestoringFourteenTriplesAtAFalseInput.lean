import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-! Fourteen triples suffice for a constant-size change of inputs which
gives all signals inside a single copy of SAT a common negative supporter.
The right bucket can price the weight of the spare byte. -/
namespace Fourteen

abbrev Assignment := Fin 6 → Bool
abbrev Byte := Fin 8 → Bool
abbrev Block := Fin 14 → Byte
abbrev Payload := Assignment × (Fin 14 → Fin 7 → Bool)
abbrev Tape := Fin 13 → Byte

theorem room : Fintype.card Payload = Fintype.card Tape := by
  norm_num [Payload,Assignment,Tape,Byte,Fintype.card_fun]

noncomputable def pack : Payload ≃ Tape := Fintype.equivOfCardEq room

def erase (pos : Fin 14 → Fin 8) (x : Block) : Fin 14 → Fin 7 → Bool :=
  fun t => Fin.removeNth (α := fun _ => Bool) (pos t) (x t)

def fill (pos : Fin 14 → Fin 8) (a : Fin 14 → Fin 7 → Bool) : Block :=
  fun t => Fin.insertNth (α := fun _ => Bool) (pos t) true (a t)

theorem fill_erase (pos : Fin 14 → Fin 8) (x : Block)
    (yes : ∀ t, x t (pos t) = true) : fill pos (erase pos x) = x := by
  funext t
  unfold fill erase
  rw [← yes t]
  exact Fin.insertNth_self_removeNth (α := fun _ => Bool) (pos t) (x t)

def blank : Byte := fun _ => false

variable {O A B : Type}

structure Print (O : Type) where
  first : Block
  rest : O
  spare : Byte

/-- The code uses a marker and thirteen remaining bytes. -/
noncomputable def marked (p : Payload) : Block :=
  Fin.cons blank (pack p)

noncomputable def recover (x : Block) : Payload :=
  pack.symm (Fin.tail x)

theorem marked_zero (p : Payload) : marked p 0 = blank := rfl

theorem read_back (p : Payload) : recover (marked p) = p := by
  unfold recover marked
  simp

structure Catalogue (O : Type) where
  accepts : Print O → Prop
  pos : Assignment → Fin 14 → Fin 8
  witness : ∀ x, accepts x → ∃ a, ∀ i, x.first i (pos a i) = true
  other : ∀ x, accepts x → x.spare ≠ blank

namespace Catalogue
variable (S : Catalogue O)

def good (x : Print O) := x.first 0 ≠ blank

theorem open_first (x : Print O) (yes : S.accepts x) : good x := by
  obtain ⟨a,h⟩ := S.witness x yes
  intro closed
  specialize h 0
  rw [closed] at h
  contradiction

noncomputable def decode (x : Print O) : Print O := by
  classical
  exact if good x then x else
    {x with first := fill (S.pos (recover x.first).1) (recover x.first).2}

theorem restored (x : Print O) (yes : S.accepts x) : S.decode x = x := by
  simp [decode,S.open_first x yes]

theorem alternate (x : Print O) (yes : S.accepts x) :
    ∃ z, ¬ S.accepts z ∧ z.spare = x.spare ∧ S.decode z = x := by
  obtain ⟨a,ha⟩ := S.witness x yes
  let z := {x with first := marked (a,erase (S.pos a) x.first)}
  have off : ¬good z := fun nz => nz (marked_zero (a,erase (S.pos a) x.first))
  refine ⟨z,fun sat => off (S.open_first z sat),rfl,?_⟩
  rw [decode, if_neg off]
  simpa [z,read_back] using
    congrArg (fun b => {x with first := b}) (fill_erase (S.pos a) x.first ha)

def left (f : Block → O → A) (a : A) (x : Print O) := good x ∧ f x.first x.rest = a
def right (h : Byte → B) (b : B) (x : Print O) :=
  S.accepts (S.decode x) ∧ h x.spare = b

theorem split (f : Block → O → A) (h : Byte → B) (x : Print O) :
    (∃ a b, left f a x ∧ S.right h b x) ↔ S.accepts x := by
  constructor
  · rintro ⟨a,b,⟨ok,_⟩,val,_⟩
    simpa [decode,ok] using val
  · intro ok
    exact ⟨_,_,⟨S.open_first x ok,rfl⟩, by rw [S.restored x ok]; exact ok,rfl⟩

/-- Every earlier name either ignores the spare byte (this includes
the decoder), or is a function of the decoded print and spare byte
(this includes the starting circuit and all right arms). -/
def Earlier (v : Print O → Prop) : Prop :=
  (∃ f : Block → O → Prop, ∀ x, v x ↔ f x.first x.rest) ∨
  (∃ h : Print O → Byte → Prop, ∀ x, v x ↔ h (S.decode x) x.spare)

theorem support (x : Print O) (yes : S.accepts x) :
    ∃ y z, ¬ S.accepts y ∧ ¬ S.accepts z ∧
      ∀ v, S.Earlier v → v x → v y ∨ v z := by
  obtain ⟨z,nz,same,restore⟩ := S.alternate x yes
  let y := {x with spare := blank}
  refine ⟨y,z,fun sat => S.other y sat rfl,nz,?_⟩
  rintro v (⟨f,h⟩|⟨g,h⟩) val
  · exact Or.inl ((h y).mpr ((h x).mp val))
  · right
    rw [h x,S.restored x yes] at val
    rwa [h z,restore,same]

theorem arms (f : Block → O → A) (h : Byte → B) (a : A) (b : B) :
    S.Earlier (left f a) ∧ S.Earlier (S.right h b) ∧
      ∀ y, ¬S.accepts y → ¬ (left f a y ∧ S.right h b y) := by
  exact ⟨.inl ⟨fun t z => t 0 ≠ blank ∧ f t z = a,fun _ => Iff.rfl⟩,
    .inr ⟨fun z t => S.accepts z ∧ h t = b,fun _ => Iff.rfl⟩,
    fun y no v => no ((S.split f h y).mp ⟨a,b,v⟩)⟩

end Catalogue
end Fourteen

#print axioms Fourteen.Catalogue.alternate
#print axioms Fourteen.Catalogue.split
#print axioms Fourteen.Catalogue.support
#print axioms Fourteen.Catalogue.arms
