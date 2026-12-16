import SupportBudgetExample
import SupportBudgetBalanced

namespace CompactFusion.Budget

open ProofTree Finset

namespace Layout

variable {n k : ℕ} (L : Layout n k)

def tree (x : Word n) : Prop :=
  ((∀ i ∈ L.rest, x i = true) ∧ (x L.c = true ∨ x L.a = true ∨ x L.b = true)) ∨
    ∃ j ∈ L.right, x j = true

theorem on_promise (x : Word n) (h : L.pos x ∨ L.neg x) : L.tree x ↔ L.wrong x := by
  rcases h with p|t
  · have on : L.tree x := by
      obtain ⟨j,hj,u⟩ := p.1
      by_cases ja : j = L.a
      · exact .inl ⟨p.2.2.2,.inr (.inl (ja ▸ u))⟩
      by_cases jb : j = L.b
      · exact .inl ⟨p.2.2.2,.inr (.inr (jb ▸ u))⟩
      exact .inr ⟨j,mem_insert_of_mem (mem_erase.mpr ⟨jb,mem_erase.mpr ⟨ja,hj⟩⟩),u⟩
    exact iff_of_true on (L.cover x p)
  · constructor
    · rintro (⟨all,c|a|b⟩|⟨j,hj,u⟩)
      · refine .inr (.inl ?_)
        intro i hi
        by_cases e : i = L.c
        · exact e.symm ▸ c
        · exact all i (mem_erase.mpr ⟨e,hi⟩)
      · exact False.elim (Bool.false_ne_true ((t _ L.aX).symm.trans a))
      · exact False.elim (Bool.false_ne_true ((t _ L.bX).symm.trans b))
      · rcases mem_insert.mp hj with rfl|e
        · exact .inr (.inr u)
        · have a := t j (mem_of_mem_erase (mem_of_mem_erase e))
          exact False.elim (Bool.false_ne_true (a.symm.trans u))
    · rintro (p|all|v)
      · exact False.elim (L.apart x p t)
      · exact .inl ⟨fun i r => all i (mem_of_mem_erase r),.inl (all _ L.cY)⟩
      · exact .inr ⟨L.z,mem_insert_self _ _,v⟩

theorem build :
    ∃ (C : Net n) (g : C.I), C.Shows L.pos L.neg L.wrong g ∧ C.Blocks L.pos L.neg g ∧
      C.size + 1 = n ∧ C.G.depth g ≤ k + 4 := by
  have simple (i) (h : i ∈ L.X) :
      Net.Build L.neg L.pos (fun x => x i = true) 0 0 :=
    Net.literal i (fun _ _ _ _ no => no i h)
  have first : Net.Build L.neg L.pos (fun x => x L.c = true) 0 0 :=
    Net.literal _ (fun _ p u => False.elim (Bool.false_ne_true (p.2.2.1.symm.trans u)))
  have stem := first.join ((simple _ L.aX).join (simple _ L.bX))
  have left := (Net.balanced_and L.neg L.rest _ L.rest_card).meet stem
  have safe : ∀ j ∈ L.right, ∀ x, L.pos x → x j = true → ∀ y, L.neg y → y j = false := by
    intro j h x p u y t
    rcases mem_insert.mp h with rfl|e
    · exact False.elim (Bool.false_ne_true (p.2.1.symm.trans u))
    · exact t j (mem_of_mem_erase (mem_of_mem_erase e))
  have result := left.join (Net.balanced_or L.right _ L.right_card safe)
  obtain ⟨C,g,s,d,w,b⟩ := result.finish
  refine ⟨C,g,fun x h => (w x).trans (L.on_promise x h),b,?_,?_⟩
  · have m := L.total
    rw [L.m,L.t] at m
    have l : 0 < 2 ^ (k+2) := Nat.pow_pos (by decide)
    have r : 0 < 2 ^ (k+3) := Nat.pow_pos (by decide)
    omega
  · omega

theorem sharp :
    (∃ (C : Net n) (g : C.I), C.Shows L.pos L.neg L.wrong g ∧ C.Blocks L.pos L.neg g ∧
      C.size + 1 = n ∧ C.G.depth g = k + 4 ∧
      ∃ (E : Net n) (f q : E.I), C.Split L.neg g E f q ∧ E.Joint L.pos L.neg L.wrong f q ∧
        E.size + 2 = n ∧ E.G.depth f = k + 4 ∧ E.G.depth q = k + 4) ∧
    (∀ (D : Net n) (i : D.I), D.Shows L.pos L.neg L.wrong i → n ≤ D.size + 1) ∧
    (∀ (E : Net n) (f q : E.I), E.Joint L.pos L.neg L.wrong f q →
      n ≤ E.size + 2 ∧ k + 4 ≤ E.G.depth f ∧ k + 4 ≤ E.G.depth q) := by
  have low (E : Net n) (f q : E.I) (j : E.Joint L.pos L.neg L.wrong f q) :
      n ≤ E.size + 2 := by
    obtain ⟨C,g,t,_,a,o,_⟩ := ((Net.full L.apart L.cover).mpr j).close
    have m := L.necessary C g t
    unfold Net.size at *
    omega
  refine ⟨?_,L.necessary,fun E f q j => ⟨low _ _ _ j,L.both_late E f q j⟩⟩
  obtain ⟨C,g,w,b,c,d⟩ := L.build
  obtain ⟨y,t⟩ := L.y_wrong
  obtain ⟨E,f,q,s⟩ := C.pointwise L.neg g ⟨_,y,(w _ (.inr y)).mpr t⟩
  have joint : E.Joint L.pos L.neg L.wrong f q := by
    intro x h
    rcases h with p|u
    · have v := (w x (.inl p)).mpr (L.cover x p)
      have z := b x p
      simp [p,s.lost x v z,s.support,z]
    · have no : ¬L.pos x := fun v => L.apart x v u
      simp [no,s.reject x u,s.on_negatives u,w x (.inr u)]
  obtain ⟨df,dq⟩ := L.both_late E f q joint
  have u := s.first
  have v := s.second
  refine ⟨C,g,w,b,c,by omega,E,f,q,s,joint,?_,by omega,by omega⟩
  have a := s.andCount
  have p := L.x_pos L.aX
  have o := s.saves ((w _ (.inl p)).mpr (L.cover _ p)) (b _ p)
  have t := low _ _ _ joint
  unfold Net.size at *
  omega

end Layout

/-- From depth four on, both extracted outputs may need every level, even
without any gate ceiling. This is compatible with the exact savings on size. -/
theorem both_at_depth (d : ℕ) (big : 4 ≤ d) :
    ∃ (n : ℕ) (X Y J : Word n → Prop),
      (∃ x, X x) ∧ (∀ x, X x → ¬ Y x) ∧ (∀ x, X x → J x) ∧ (∃ y, Y y ∧ J y) ∧
      (∃ (C : Net n) (g : C.I), C.Blocks X Y g ∧ C.Shows X Y J g ∧
         C.G.depth g = d ∧ IsLeast (Net.wrongSizes X Y J X) C.size) ∧
      (∀ (E : Net n) (f q : E.I), E.Joint X Y J f q →
        d ≤ E.G.depth f ∧ d ≤ E.G.depth q) := by
  obtain ⟨n,⟨L⟩⟩ := Layout.make (d-4)
  obtain ⟨⟨C,g,w,b,c,t,_⟩,m,_⟩ := L.sharp
  refine ⟨n,L.pos,L.neg,L.wrong,⟨_,L.x_pos L.aX⟩,L.apart,L.cover,⟨_,L.y_wrong⟩,
    ⟨C,g,b,w,by omega,⟨C,g,w,b,rfl⟩,?_⟩,?_⟩
  · rintro k ⟨D,i,u,_,s⟩
    have z := m _ _ u
    omega
  · intro E f q p
    have a := L.both_late E f q p
    omega

#print axioms Layout.sharp
#print axioms both_at_depth

end CompactFusion.Budget
