import TwoTestsForSupportingACertificate

namespace CompactFusion.ProofTree

variable {I Z : Type*} {D : DAG I Z} {Y : Z → Prop} {x : Z}
    {P B : I → Prop} {cut : I → I → Prop} {w : I → Prop}

/-- The change is at the use, not at a shared child. No gate outside
the crossing ORs changes its operation. -/
structure Bypassed (D : DAG I Z) (x : Z) (cut : I → I → Prop) (w : I → Prop) : Prop where
  source : ∀ i, D.node i = .source → (w i ↔ D.val i x)
  meet : ∀ i a b, D.node i = .meet a b → (w i ↔ w a ∧ w b)
  join : ∀ i a b, D.node i = .join a b →
    (w i ↔ (¬cut i a ∧ w a) ∨ (¬cut i b ∧ w b))

theorem Bypassed.exact_union (ev : Bypassed D x cut w)
    (labels : ∀ i a, cut i a → B a) :
    (∃ i, B i ∧ w i) ↔ ∃ i, B i ∧ D.val i x := by
  have lower : ∀ n i, D.depth i < n → w i → D.val i x := by
    intro n
    induction n with
    | zero => intro i d; omega
    | succ n ih =>
      intro i d val
      cases op : D.node i with
      | source => exact (ev.source i op).mp val
      | meet a b =>
        obtain ⟨da,db,e⟩ := D.andGate op
        obtain ⟨l,r⟩ := (ev.meet i a b op).mp val
        exact (e x).mpr ⟨ih a (by omega) l, ih b (by omega) r⟩
      | join a b =>
        obtain ⟨da,db,e⟩ := D.orGate op
        rcases (ev.join i a b op).mp val with l|r
        · exact (e x).mpr (.inl (ih a (by omega) l.2))
        · exact (e x).mpr (.inr (ih b (by omega) r.2))
  constructor
  · rintro ⟨i,k,v⟩
    exact ⟨i,k,lower (D.depth i + 1) i (Nat.lt_succ_self _) v⟩
  rintro ⟨g,kg,vg⟩
  by_contra no
  have use : ∀ i a, w a → ¬ cut i a :=
    fun i a v h => no ⟨a,labels i a h,v⟩
  have upper : ∀ n i, D.depth i < n → D.val i x → w i := by
    intro n
    induction n with
    | zero => intro i d; omega
    | succ n ih =>
      intro i d val
      cases op : D.node i with
      | source => exact (ev.source i op).mpr val
      | meet a b =>
        obtain ⟨da,db,e⟩ := D.andGate op
        obtain ⟨l,r⟩ := (e x).mp val
        exact (ev.meet i a b op).mpr ⟨ih a (by omega) l, ih b (by omega) r⟩
      | join a b =>
        obtain ⟨da,db,e⟩ := D.orGate op
        apply (ev.join i a b op).mpr
        rcases (e x).mp val with l|r
        · have t := ih a (by omega) l
          exact .inl ⟨use i a t,t⟩
        · have t := ih b (by omega) r
          exact .inr ⟨use i b t,t⟩
  exact no ⟨g,kg,upper (D.depth g + 1) g (Nat.lt_succ_self _) vg⟩

/-- P is the upper part that is still supported on the negative set.
B is the first boundary of signals without such support. -/
structure Upper (D : DAG I Z) (Y : Z → Prop) (P B : I → Prop) : Prop where
  ok : ∀ i, P i → somewhere Y (D.val i)
  empty : ∀ i, B i → ¬somewhere Y (D.val i)
  meet : ∀ i a b, P i → D.node i = .meet a b → P a ∧ P b
  join : ∀ i a b, P i → D.node i = .join a b → (P a ∨ B a) ∧ (P b ∨ B b)

theorem Upper.extraction {g : I} (up : Upper D Y P B)
    (rg : P g) (ev : Bypassed D x cut w) (labels : ∀ i a, cut i a → B a) :
    ((D.val g x ∧ ¬ Live D Y g x) → ∃ i, B i ∧ w i) ∧
      ((∃ i, B i ∧ w i) → ¬ Y x) := by
  rw [ev.exact_union labels]
  refine ⟨?_,?_⟩
  · rintro ⟨hit,blocked⟩
    by_contra no
    have follow : ∀ i, P i ∨ B i → D.val i x → P i := by
      rintro i (good|bad) v
      · exact good
      · exact False.elim (no ⟨i,bad,v⟩)
    have keep : ∀ n i, D.depth i < n → P i → D.val i x → Live D Y i x := by
      intro n
      induction n with
      | zero => intro i d; omega
      | succ n ih =>
        intro i d hi v
        have k := up.ok i hi
        cases op : D.node i with
        | source => exact .source op v k
        | meet a b =>
          obtain ⟨da,db,e⟩ := D.andGate op
          obtain ⟨l,r⟩ := (e x).mp v
          obtain ⟨pa,pb⟩ := up.meet i a b hi op
          exact .meet op k (ih a (by omega) pa l) (ih b (by omega) pb r)
        | join a b =>
          obtain ⟨da,db,e⟩ := D.orGate op
          obtain ⟨pa,pb⟩ := up.join i a b hi op
          rcases (e x).mp v with l|r
          · exact .fst op k (ih a (by omega) (follow a pa l) l)
          · exact .snd op k (ih b (by omega) (follow b pb r) r)
    exact blocked (keep (D.depth g + 1) g (Nat.lt_succ_self _) rg hit)
  · rintro ⟨i,hb,v⟩ hy
    exact up.empty i hb ⟨x,hy,v⟩

#print axioms Bypassed.exact_union
#print axioms Upper.extraction

end CompactFusion.ProofTree
