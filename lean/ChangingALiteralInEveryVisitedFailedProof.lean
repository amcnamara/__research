import CompactFusionMasks

/-! The possible answers after holding a small view fixed are projections
of real negative rows. Extending by a parent and both operands suffices to
locate a two-way split on a negative source of any selected proof. -/
namespace CompactFusion.LocalSplit

variable {I P : Type*}
abbrev Word (P : Type*) := P → Prop

structure View (D : DAG I (Word P)) (no : Word P → Prop) where
  bit : P → Prop → Prop
  gate : I → Prop → Prop
  openGate : ∀ i, ∃ b, gate i b
  backed : ∀ i b, gate i b → ∃ z, no z ∧ (D.val i z ↔ b)
  three : ∀ i b, gate i b → ∀ j k,
    ∃ z, no z ∧ (D.val i z ↔ b) ∧ gate j (D.val j z) ∧ gate k (D.val k z)
  input : ∀ i b, gate i b → ∀ p,
    ∃ z, no z ∧ (D.val i z ↔ b) ∧ bit p (z p)

variable {D : DAG I (Word P)} {no : Word P → Prop}

def base (S : View D no) (p : P) : Prop := ¬S.bit p False

inductive Visit (D : DAG I (Word P)) (x : Word P) (R : I → Prop) : I → Prop
  | leaf {i} (src : D.node i = .source) (chosen : R i)
      (yes : D.val i x) : Visit D x R i
  | meet {i j k} (row : D.node i = .meet j k)
      (a : Visit D x R j) (b : Visit D x R k) : Visit D x R i
  | left {i j k} (row : D.node i = .join j k)
      (a : Visit D x R j) : Visit D x R i
  | right {i j k} (row : D.node i = .join j k)
      (b : Visit D x R k) : Visit D x R i

def signed (D : DAG I (Word P)) :=
  ∀ i, D.node i = .source →
    (∀ x y, D.val i x ↔ D.val i y) ∨
    (∃ p, ∀ x, D.val i x ↔ x p) ∨ (∃ p, ∀ x, D.val i x ↔ ¬x p)

def split (S : View D no) (R : I → Prop) :=
  ∃ i p, R i ∧ D.node i = .source ∧ (∀ x, D.val i x ↔ ¬x p) ∧
    S.bit p False ∧ S.bit p True

theorem descend (S : View D no) (lit : signed D) {R : I → Prop} {g : I}
    (tree : Visit D (base S) R g) (miss : S.gate g False) : split S R := by
  induction tree with
  | @leaf i src chosen hit =>
    rcases lit i src with con | ⟨p,pos⟩ | ⟨p,neg⟩
    · obtain ⟨z,_,hz⟩ := S.backed _ _ miss
      exact (hz.mp ((con _ _).mp hit)).elim
    · obtain ⟨z,_,hz,h⟩ := S.input _ _ miss p
      have h0 : ¬z p := fun b => hz.mp ((pos _).mpr b)
      rw [propext (iff_false_intro h0)] at h
      exact (((pos _).mp hit) h).elim
    · obtain ⟨z,_,hz,h⟩ := S.input _ _ miss p
      have h1 : z p := Classical.byContradiction (fun b => hz.mp ((neg _).mpr b))
      rw [propext (iff_true_intro h1)] at h
      exact ⟨i,p,chosen,src,neg,Classical.byContradiction ((neg _).mp hit),h⟩
  | @meet i j k row _ _ lj lk =>
    obtain ⟨z,_,hz,hj,hk⟩ := S.three _ _ miss j k
    by_cases h : D.val j z
    · have v : ¬D.val k z := fun b => hz.mp (((D.andGate row).2.2 z).mpr ⟨h,b⟩)
      rw [propext (iff_false_intro v)] at hk
      exact lk hk
    · rw [propext (iff_false_intro h)] at hj
      exact lj hj
  | @left i j k row _ lj =>
    obtain ⟨z,_,hz,hj,_⟩ := S.three _ _ miss j k
    have v : ¬D.val j z := fun b => hz.mp (((D.orGate row).2.2 z).mpr (.inl b))
    rw [propext (iff_false_intro v)] at hj
    exact lj hj
  | @right i j k row _ lk =>
    obtain ⟨z,_,hz,_,hk⟩ := S.three _ _ miss j k
    have v : ¬D.val k z := fun b => hz.mp (((D.orGate row).2.2 z).mpr (.inr b))
    rw [propext (iff_false_intro v)] at hk
    exact lk hk

theorem branch (S : View D no) (lit : signed D) {R : I → Prop} {g : I}
    (tree : Visit D (base S) R g) (dead : ∀ z, no z → ¬D.val g z) :
    split S R := by
  obtain ⟨b,h⟩ := S.openGate g
  obtain ⟨z,n,hz⟩ := S.backed _ _ h
  have nb : ¬b := fun u => dead z n (hz.mpr u)
  rw [propext (iff_false_intro nb)] at h
  exact descend S lit tree h

end CompactFusion.LocalSplit

#print axioms CompactFusion.LocalSplit.branch
