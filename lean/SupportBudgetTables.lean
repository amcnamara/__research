import SupportBudgetExtensions

/-!
Witness finiteness of both optima. Every truth table on the whole Boolean
cube can be appended to a network with enough sources. In particular no
promise about an efficient synthesis procedure enters the size identity.
-/

namespace CompactFusion.Budget.Net

open scoped Classical

variable {n : ℕ}

def Ready (C : Net n) := ∀ p : Pin n, ∃ i : C.I, ∀ x, C.G.val i x ↔ test p x

def pins (n : ℕ) : Net n where
  I := Pin n
  finite := inferInstance
  G :=
    { node := fun _ => .source
      depth := fun _ => 0
      val := test
      andGate := fun h => nomatch h
      orGate := fun h => nomatch h }
  signed i _ := ⟨rfl,i,fun _ => .rfl⟩

theorem ready_pins (n : ℕ) : (pins n).Ready := fun p => ⟨p,fun _ => .rfl⟩

theorem Copy.ready {C D : Net n} {r : C.I → D.I} (e : Copy C D r) (h : C.Ready) :
    D.Ready := by
  intro p
  obtain ⟨i,v⟩ := h p
  exact ⟨r i,fun x => (e.val i x).trans (v x)⟩

theorem row (C : Net n) (h : C.Ready) (y : Word n) (A : Finset (Fin n)) :
    ∃ (D : Net n) (r : C.I → D.I) (i : D.I),
      Copy C D r ∧ ∀ x, D.G.val i x ↔ ∀ j ∈ A, x j = y j := by
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨i,t⟩ := h (none,true)
    exact ⟨C,id,i,self_copy _,fun x => by simp [t,test]⟩
  | @insert a A _ ih =>
    obtain ⟨D,r,i,e,v⟩ := ih
    obtain ⟨j,w⟩ := h (some a,y a)
    let op := Node.meet (r j) i
    refine ⟨D.extend op,some ∘ r,none,e.trans (D.copy_extend op),?_⟩
    intro x
    change D.G.val (r j) x ∧ D.G.val i x ↔ _
    simp [e.val,w,test,v]

theorem table (C : Net n) (h : C.Ready) (A : Finset (Word n)) :
    ∃ (D : Net n) (r : C.I → D.I) (i : D.I),
      Copy C D r ∧ ∀ x, D.G.val i x ↔ x ∈ A := by
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨i,t⟩ := h (none,false)
    exact ⟨C,id,i,self_copy _,fun x => by simp [t,test]⟩
  | @insert a A _ ih =>
    obtain ⟨D,r,i,e,v⟩ := ih
    obtain ⟨E,s,j,e',w⟩ := D.row (e.ready h) a Finset.univ
    let op := Node.join j (s i)
    refine ⟨E.extend op,some ∘ s ∘ r,none,(e.trans e').trans (E.copy_extend op),?_⟩
    intro x
    change E.G.val j x ∨ E.G.val (s i) x ↔ _
    rw [w,e'.val,v,Finset.mem_insert]
    apply or_congr _ .rfl
    exact ⟨fun t => funext fun l => t l (Finset.mem_univ l),fun t l _ => congrFun t l⟩

theorem total (C : Net n) (h : C.Ready) (T : Word n → Prop) :
    ∃ (D : Net n) (r : C.I → D.I) (i : D.I),
      Copy C D r ∧ ∀ x, D.G.val i x ↔ T x := by
  obtain ⟨D,r,i,e,v⟩ := C.table h (Finset.univ.filter T)
  exact ⟨D,r,i,e,fun x => by simp [v]⟩

theorem two_tables (F Q : Word n → Prop) :
    ∃ (D : Net n) (f q : D.I), ∀ x, (D.G.val f x ↔ F x) ∧ (D.G.val q x ↔ Q x) := by
  obtain ⟨D,_,f,e,v⟩ := (pins n).total (ready_pins n) F
  obtain ⟨E,r,q,c,w⟩ := D.total (e.ready (ready_pins n)) Q
  exact ⟨E,r f,q,fun x => ⟨(c.val f x).trans (v x),w x⟩⟩

#print axioms two_tables

end CompactFusion.Budget.Net
