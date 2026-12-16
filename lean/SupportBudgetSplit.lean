import SupportBudgetAssembly

namespace CompactFusion.Budget.Net

open ProofTree
open scoped Classical

variable {n : ℕ}

/-- Both wires refer to the same collection of paid names. If no input is
lost the boundary may be empty and the first output is free zero. -/
structure Split (C : Net n) (Y : Word n → Prop) (g : C.I) (E : Net n) (f q : E.I) : Prop where
  andCount : E.ands = C.ands
  orCount : E.ors + (C.bypass Y (C.border Y g)).card = C.ors + ((C.border Y g).card - 1)
  front : (C.border Y g).card ≤ (C.bypass Y (C.border Y g)).card
  first : E.G.depth f ≤ C.G.depth g
  second : E.G.depth q ≤ C.G.depth g
  union : ∀ x, E.G.val f x ↔ ∃ i ∈ C.border Y g, C.G.val i x
  support : ∀ x, E.G.val q x ↔ C.Supported Y g x
  lists : ∀ H, (∀ x, H x → Y x) → ∀ x, E.Supported H q x ↔ C.Supported H g x
  lost : ∀ x, C.G.val g x → ¬ C.Supported Y g x → E.G.val f x
  reject : E.Reject Y f

variable (C : Net n) (Y : Word n → Prop)

/-- The pointwise claim on an arbitrary finite network. Construction
requires the negative trace labels, but no restriction on reuse, the two
source signs, or how the negatives were chosen. -/
theorem pointwise (g : C.I) (hit : somewhere Y (C.G.val g)) :
    ∃ (E : Net n) (f q : E.I), Split C Y g E f q := by
  let B := C.border Y g
  have dk : C.Dark Y B := C.border_dark Y g
  have up := C.upper Y B dk
  have top : C.kept Y B g := ⟨hit,Finset.Subset.refl _⟩
  have pay : ∀ i j, C.cut Y B i j → j ∈ B := fun _ _ h => h.2
  obtain ⟨E,e,f,copy,ae,oe,df,t⟩ := C.assemble Y g B (Finset.Subset.refl _)
    (C.reduced Y B dk) (C.wire Y B dk) (C.delay_wire Y B dk)
  let q := e (C.wire Y B dk g)
  have corrected (x) : E.G.val f x ↔ ∃ i ∈ B, C.revised Y B x i := by
    rw [t x]
    exact exists_congr fun i => and_congr .rfl (C.eval_wire Y B dk i x)
  refine ⟨E,f,q,ae.trans (C.reduced_ands Y B dk),?_,C.funding Y g hit,df,?_,?_,?_,?_,?_,?_⟩
  · have toll := C.reduced_ors Y B dk
    change E.ors + (C.bypass Y B).card = C.ors + (B.card - 1)
    omega
  · unfold q
    rw [copy.depth]
    exact C.delay_wire Y B dk g
  · intro x
    exact (corrected x).trans ((C.revised_spec Y B x).exact_union pay)
  · intro x
    rw [C.supported_iff,copy.val, C.eval_wire]
    exact up.remainder (C.revised_spec Y B x)
      (fun _ _ _ h op => C.routed Y B dk h op) g top
  · intro H sub x
    rw [C.supported_iff,E.supported_iff,copy.live]
    exact C.residual Y B dk H sub x top
  · intro x h no
    exact (corrected x).mpr ((up.extraction top (C.revised_spec Y B x) pay).1
      ⟨h,fun p => no ((C.supported_iff _ _ _).mpr p)⟩)
  · intro y hy val
    exact (up.extraction top (C.revised_spec Y B y) pay).2 ((corrected y).mp val) hy

variable {C Y} {g : C.I} {E : Net n} {f q : E.I}

theorem Split.saves (s : Split C Y g E f q) {x}
    (v : C.G.val g x) (b : ¬ C.Supported Y g x) : E.ors + 1 ≤ C.ors := by
  obtain ⟨i,hi,_⟩ := (s.union x).mp (s.lost x v b)
  have pos : 0 < (C.border Y g).card := Finset.card_pos.mpr ⟨i,hi⟩
  have pair := s.front
  have count := s.orCount
  omega

theorem Split.neverMore (s : Split C Y g E f q) : E.ors ≤ C.ors := by
  have pair := s.front
  have count := s.orCount
  omega

theorem Split.on_negatives (s : Split C Y g E f q) {y} (hy : Y y) :
    E.G.val q y ↔ C.G.val g y := by
  rw [s.support,C.supported_iff]
  exact ⟨fun h => h.value, fun v => preserve (fun _ h => ⟨y,hy,h⟩) _ v⟩

/-- No disjointness, nonemptiness or promise-totality assumption is needed
for the equivalence of feasibility at fixed budgets. -/
theorem decision_iff (X Y : Word n → Prop) (a o d : ℕ) :
    (∃ (C : Net n) (g : C.I), C.Fits a o d g ∧ C.Cover X g ∧ C.Blocks X Y g) ↔
     ∃ (C : Net n) (g : C.I), C.Fits a o d g ∧ C.Cover X g ∧ C.Reject Y g := by
  constructor
  · rintro ⟨D,i,bud,yes,block⟩
    by_cases h : somewhere Y (D.G.val i)
    · obtain ⟨L,u,v,s⟩ := D.pointwise Y i h
      refine ⟨L,u,⟨?_,s.neverMore.trans bud.2.1,s.first.trans bud.2.2⟩,
        fun x hx => s.lost x (yes x hx) (block x hx),s.reject⟩
      rw [s.andCount]
      exact bud.1
    · exact ⟨D,i,bud,yes,fun y hy t => h ⟨y,hy,t⟩⟩
  · rintro ⟨D,i,bud,yes,no⟩
    exact ⟨D,i,bud,yes,D.dead_blocks X no⟩

#print axioms pointwise
#print axioms decision_iff

end CompactFusion.Budget.Net
