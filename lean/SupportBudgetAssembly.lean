import SupportBudgetBypass

/-!
Give shared boundary names to just one branch. Each branch is constructed as
an extension of the network that already contains all previous branches.
Thus no earlier computation is copied, even when one arrival uses another.
-/

namespace CompactFusion.Budget.Net

open ProofTree
open scoped Classical

variable {n : ℕ} (C : Net n)

/-- A binary OR of the requested distinct names can be built at this depth
on top of *any* supplied wires meeting their respective deadlines.
The supply map need not be injective. -/
def Gathers (S : Finset C.I) (d : ℕ) : Prop :=
  ∀ (D : Net n) (r : C.I → D.I), (∀ i, D.G.depth (r i) ≤ C.G.depth i) →
    ∃ (E : Net n) (e : D.I → E.I) (f : E.I), Copy D E e ∧
      E.ands = D.ands ∧ E.ors = D.ors + (S.card - 1) ∧ E.G.depth f ≤ d ∧
      ∀ x, E.G.val f x ↔ ∃ i ∈ S, D.G.val (r i) x

theorem gathers_empty (d : ℕ) : C.Gathers ∅ d := by
  intro D r _
  refine ⟨D.extend .source, some, none, D.copy_extend _, ?_,?_,?_,?_⟩
  · rw [extend_ands]; rfl
  · rw [extend_ors]; rfl
  · exact Nat.zero_le _
  · intro x
    change False ↔ _
    simp

theorem gathers_single (i : C.I) : C.Gathers {i} (C.G.depth i) := by
  intro D r ontime
  refine ⟨D,id,r i,self_copy _,rfl,by simp,ontime i,?_⟩
  intro x
  simp

variable {C} {S T : Finset C.I} {d a b : ℕ}

theorem Gathers.weaken (p : C.Gathers S a) (h : a ≤ d) : C.Gathers S d := by
  intro D r ontime
  obtain ⟨E,e,f,v,t,u,i,z⟩ := p D r ontime
  exact ⟨E,e,f,v,t,u,i.trans h,z⟩

theorem Gathers.combine (p : C.Gathers S a) (q : C.Gathers T b)
    (ad : a < d) (bd : b < d) (dis : Disjoint S T) : C.Gathers (S ∪ T) d := by
  by_cases hs : S = ∅
  · rw [hs,Finset.empty_union]
    exact q.weaken bd.le
  by_cases ht : T = ∅
  · rw [ht,Finset.union_empty]
    exact p.weaken ad.le
  have ps := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  have pt := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
  intro D r ontime
  obtain ⟨L,l,i,cl,al,ol,dl,vl⟩ := p D r ontime
  obtain ⟨R,u,j,cr,ar,ur,dr,vr⟩ := q L (l ∘ r)
    (fun k => by rw [Function.comp_apply,cl.depth]; exact ontime k)
  let op : Node R.I := .join (u i) j
  refine ⟨R.extend op, some ∘ u ∘ l, none,
    (cl.trans cr).trans (R.copy_extend op),?_,?_,?_,?_⟩
  · rw [extend_ands, ar, al]
    rfl
  · rw [extend_ors,ur,ol,Finset.card_union_of_disjoint dis]
    have h : charge true op = 1 := rfl
    omega
  · change max (R.G.depth (u i)) (R.G.depth j) + 1 ≤ d
    rw [cr.depth]
    omega
  · intro x
    change R.G.val (u i) x ∨ R.G.val j x ↔ _
    rw [cr.val,vl,vr]
    simp only [Function.comp_apply,cl.val,Finset.mem_union]
    constructor
    · rintro (⟨k,h,t⟩ | ⟨k,h,t⟩)
      · exact ⟨k,.inl h,t⟩
      · exact ⟨k,.inr h,t⟩
    · rintro ⟨k,h,t⟩
      exact h.elim (fun v => .inl ⟨k,v,t⟩) (fun v => .inr ⟨k,v,t⟩)

variable (C) (Y : Word n → Prop)

/-- Splitting just the entire boundary at each fork could pay twice for
shared names. The induction is simultaneous over all requested subsets. -/
theorem assemble :
    ∀ g, ∀ A ⊆ C.border Y g, C.Gathers A (C.G.depth g) := by
  refine C.trace Y ?_ ?_ ?_
  · intro i h A sub
    rw [C.cold Y h] at sub
    by_cases hit : i ∈ A
    · rw [show A = {i} from Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr hit)]
      exact C.gathers_single i
    · have emp : A = ∅ := by
        refine Finset.subset_empty.mp ?_
        intro j hj
        exact False.elim (hit ((Finset.mem_singleton.mp (sub hj)) ▸ hj))
      rw [emp]
      exact C.gathers_empty _
  · intro i h op A sub
    rw [C.source_border Y h op] at sub
    rw [Finset.subset_empty.mp sub]
    exact C.gathers_empty _
  · intro i u v _ fork du dv left right A sub
    rw [fork] at sub
    let L := A ∩ C.border Y u
    have la : L ⊆ A := Finset.inter_subset_left
    have ls : L ⊆ C.border Y u := Finset.inter_subset_right
    have rs : A \ L ⊆ C.border Y v := by
      intro j hj
      obtain ⟨k,miss⟩ := Finset.mem_sdiff.mp hj
      exact (Finset.mem_union.mp (sub k)).resolve_left
        (fun jleft => miss (Finset.mem_inter.mpr ⟨k,jleft⟩))
    have both := (left L ls).combine (right _ rs) du dv Finset.disjoint_sdiff
    rwa [Finset.union_sdiff_of_subset la] at both

#print axioms assemble

end CompactFusion.Budget.Net
