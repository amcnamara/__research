import SupportBudgetRoom

namespace CompactFusion.Budget.Net

open ProofTree
open scoped Classical

variable {n : ℕ} (C : Net n) (Y : Word n → Prop)

/-- The same separate budgets allow a chosen deadline for the first output
whenever the demand fits. The second uses at most the capacity left over,
counting one for its first source and one per level. -/
theorem scheduled (g : C.I) (hit : somewhere Y (C.G.val g)) (t : ℕ)
    (cap : mass C.G.depth (C.border Y g) ≤ 2 ^ t) (time : t ≤ C.G.depth g) :
    ∃ (E : Net n) (f q : E.I), Split C Y g E f q ∧ E.G.depth f ≤ t ∧
      mass C.G.depth (C.border Y g) + (E.G.depth q + 1) ≤ 2 ^ C.G.depth g := by
  let B := C.border Y g
  have dk : C.Dark Y B := C.border_dark Y g
  have up := C.upper Y B dk
  have top : C.kept Y B g := ⟨hit,Finset.Subset.refl _⟩
  have pay : ∀ i j, C.cut Y B i j → j ∈ B := fun _ _ h => h.2
  let A := C.reduced Y B dk
  let r := C.wire Y B dk
  obtain ⟨E,e,f,c,ae,oe,df,out⟩ := C.place_at t B cap A.tight r
    (fun i => (A.span_le _).trans (C.delay_wire Y B dk i))
  have eval (x) : E.G.val f x ↔ ∃ i ∈ B, C.revised Y B x i := by
    rw [out x]
    exact exists_congr fun i => and_congr .rfl (C.eval_wire Y B dk i x)
  refine ⟨E,f,e (r g),⟨ae.trans (C.reduced_ands Y B dk),?_,C.funding Y g hit,
    df.trans time,?_,?_,?_,?_,?_,?_⟩,df,?_⟩
  · have toll := C.reduced_ors Y B dk
    change E.ors = (C.reduced Y B dk).ors + (B.card - 1) at oe
    change E.ors + (C.bypass Y B).card = C.ors + (B.card - 1)
    omega
  · rw [c.depth]
    exact (A.span_le _).trans (C.delay_wire Y B dk g)
  · intro x
    exact (eval x).trans ((C.revised_spec Y B x).exact_union pay)
  · intro x
    rw [C.supported_iff,c.val]
    exact (C.eval_wire Y B dk g x).trans (up.remainder (C.revised_spec Y B x)
      (fun _ _ _ h op => C.routed Y B dk h op) g top)
  · intro H sub x
    rw [E.supported_iff,c.live,← A.tight.supported_iff,A.tight_support,
      A.supported_iff,C.supported_iff]
    exact C.residual Y B dk H sub x top
  · intro x h no
    exact (eval x).mpr ((up.extraction top (C.revised_spec Y B x) pay).1
      ⟨h,fun p => no ((C.supported_iff _ _ _).mpr p)⟩)
  · intro y hy val
    exact (up.extraction top (C.revised_spec Y B y) pay).2 ((eval y).mp val) hy
  · rw [c.depth]
    have m := C.room Y B dk g (Finset.Subset.refl _)
    rw [slots,if_pos top.1] at m
    exact m

/-- A depth through three never forces both wires to arrive at the last
level. This includes one free output and the empty boundary. -/
theorem small (g : C.I) (hit : somewhere Y (C.G.val g))
    (s : 1 ≤ C.G.depth g) (b : C.G.depth g ≤ 3) :
    ∃ (E : Net n) (f q : E.I), Split C Y g E f q ∧
      (E.G.depth f < C.G.depth g ∨ E.G.depth q < C.G.depth g) := by
  by_cases h : mass C.G.depth (C.border Y g) ≤ 2 ^ (C.G.depth g - 1)
  · obtain ⟨E,f,q,t,dt,_⟩ := C.scheduled Y g hit _ h (by omega)
    exact ⟨E,f,q,t,.inl (by omega)⟩
  have cap := C.room Y _ (C.border_dark Y g) g (Finset.Subset.refl _)
  obtain ⟨E,f,q,t,_,dq⟩ := C.scheduled Y g hit (C.G.depth g) (by omega) le_rfl
  refine ⟨E,f,q,t,.inr ?_⟩
  have cases3 : C.G.depth g = 1 ∨ C.G.depth g = 2 ∨ C.G.depth g = 3 := by omega
  rcases cases3 with u|u|u <;> rw [u] at h dq ⊢ <;> norm_num at h dq <;> omega

#print axioms scheduled
#print axioms small

end CompactFusion.Budget.Net
