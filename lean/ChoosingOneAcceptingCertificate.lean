import ActiveFusionProjection

namespace CompactFusion.ProofTree

variable {I Z J : Type*} (D : DAG I Z)

/-- Only one live child is needed at each OR. No fan-out restriction. -/
inductive Cert (x : Z) (keep : I → Prop) : I → Prop
  | source {g} : D.node g = .source → D.val g x → keep g → Cert x keep g
  | meet {g a b} : D.node g = .meet a b → keep g →
      Cert x keep a → Cert x keep b → Cert x keep g
  | fst {g a b} : D.node g = .join a b → keep g → Cert x keep a → Cert x keep g
  | snd {g a b} : D.node g = .join a b → keep g → Cert x keep b → Cert x keep g

variable {D}

/-- A certificate is a proof of the true output, even after restrictions. -/
theorem Cert.value {x : Z} {k : I → Prop} {g} (c : Cert D x k g) : D.val g x := by
  induction c with
  | source _ t _ => exact t
  | meet e _ _ _ l r => exact ((D.andGate e).2.2 _).mpr ⟨l,r⟩
  | fst e _ _ l => exact ((D.orGate e).2.2 _).mpr (.inl l)
  | snd e _ _ r => exact ((D.orGate e).2.2 _).mpr (.inr r)

theorem Cert.kept {x : Z} {k : I → Prop} {g} (c : Cert D x k g) : k g := by
  cases c <;> assumption

theorem Cert.weaken {x : Z} {k l : I → Prop} {g} (c : Cert D x k g)
    (h : ∀ i, k i → l i) : Cert D x l g := by
  induction c with
  | source e t p => exact .source e t (h _ p)
  | meet e p _ _ left right => exact .meet e (h _ p) left right
  | fst e p _ left => exact .fst e (h _ p) left
  | snd e p _ right => exact .snd e (h _ p) right

/-- A gate restriction preserving every true name at x preserves the output there. -/
theorem preserve {x : Z} {k : I → Prop} (ok : ∀ i, D.val i x → k i) :
    ∀ g, D.val g x → Cert D x k g := by
  suffices aux : ∀ n g, D.depth g < n → D.val g x → Cert D x k g from
    fun g => aux (D.depth g + 1) g (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro g h; omega
  | succ n ih =>
    intro g b hit
    cases e : D.node g with
    | source => exact .source e hit (ok _ hit)
    | meet i j =>
      obtain ⟨di,dj,v⟩ := D.andGate e
      obtain ⟨l,r⟩ := (v _).mp hit
      exact .meet e (ok _ hit) (ih i (by omega) l) (ih j (by omega) r)
    | join i j =>
      obtain ⟨di,dj,v⟩ := D.orGate e
      rcases (v _).mp hit with l|r
      · exact .fst e (ok _ hit) (ih i (by omega) l)
      · exact .snd e (ok _ hit) (ih j (by omega) r)

/-- Licensing and upward closure suffice on the retained branches only. -/
theorem choose (F : Witness Z) (lit : Licensed D F) (g : I) :
    Cert D F.x (fun i => ¬ Loss D F i) g ↔
    Cert D F.x (fun i => F.accepts (D.val i)) g := by
  constructor
  · intro c
    induction c with
    | source e v _ => exact .source e v (lit _ e v)
    | meet e no _ _ l r =>
      exact .meet e (by
        by_contra reject
        exact no ⟨_,_,e,l.kept,r.kept,reject⟩) l r
    | fst e _ _ l =>
      exact .fst e (F.up (fun z _ h => ((D.orGate e).2.2 z).mpr (.inl h)) l.kept) l
    | snd e _ _ r =>
      exact .snd e (F.up (fun z _ h => ((D.orGate e).2.2 z).mpr (.inr h)) r.kept) r
  · intro c
    exact c.weaken (fun _ pay ⟨_,_,_,_,_,rej⟩ => rej pay)

def somewhere (Y : Z → Prop) (g : Z → Prop) := ∃ y, Y y ∧ g y

/-- With weak licenses we may keep all the nonempty gates. -/
def weak (Y : Z → Prop) (x : Z) (pos : ¬ Y x) : Witness Z where
  x := x
  neg := Y
  excludes := pos
  accepts := somewhere Y
  empty := fun ⟨_,_,h⟩ => h
  up := fun {_ _} larger ⟨y,t,p⟩ => ⟨y,t,larger y t p⟩

theorem weak_bound (F : Witness Z) (lit : Licensed D F) {g}
    (c : Cert D F.x (fun i => ¬ Loss D F i) g) :
    Cert D F.x (fun i => somewhere F.neg (D.val i)) g := by
  apply ((choose F lit g).mp c).weaken
  intro i h
  by_contra none
  exact F.empty (F.up (fun z hz p => none ⟨z,hz,p⟩) h)

open Active

/-- With exact licenses the gate must pass its coordinate box. -/
theorem exact_bound {E : DAG I (BitString J)} (F : Witness (BitString J))
    (lit : Licensed E F) (opp : ∀ i, ¬ F.accepts (fun z => z i ≠ F.x i)) {g}
    (c : Cert E F.x (fun i => ¬ Loss E F i) g) :
    Cert E F.x (fun i => Projects F.neg F.x (E.val i)) g :=
  ((choose F lit g).mp c).weaken (fun _ h => greatest F opp h)

/-- The difference of the two circuits decides the class. This handles
candidates with false positives, including constant-true decision outputs. -/
theorem recover {Y : Z → Prop} {k : Z → I → Prop} {g}
    (neg : ∀ y, Y y → ∀ i, D.val i y → k y i)
    (blocked : ∀ x, ¬ Y x → D.val g x ∧ ¬ Cert D x (k x) g) (z : Z) :
    (D.val g z ∧ ¬ Cert D z (k z) g) ↔ ¬ Y z := by
  exact ⟨fun ⟨v,no⟩ y => no (preserve (neg z y) g v), blocked z⟩

#print axioms CompactFusion.ProofTree.Cert.value
#print axioms CompactFusion.ProofTree.choose
#print axioms CompactFusion.ProofTree.weak_bound
#print axioms CompactFusion.ProofTree.exact_bound
#print axioms CompactFusion.ProofTree.recover

end CompactFusion.ProofTree
