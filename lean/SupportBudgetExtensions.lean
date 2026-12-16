import SupportBudgetNetwork

namespace CompactFusion.Budget.Net

open ProofTree

variable {I J : Type} {n : ℕ}

def rewire (r : I → J) : Node I → Node J
  | .source => .source
  | .meet a b => .meet (r a) (r b)
  | .join a b => .join (r a) (r b)

@[simp] theorem charge_rewire (r : I → J) (op : Node I) (k : Bool) :
    charge k (rewire r op) = charge k op := by
  cases op <;> cases k <;> rfl

/-- A simultaneous inclusion of a whole network, with its named gates. -/
structure Copy (C D : Net n) (r : C.I → D.I) : Prop where
  inj : Function.Injective r
  node : ∀ i, D.G.node (r i) = rewire r (C.G.node i)
  depth : ∀ i, D.G.depth (r i) = C.G.depth i
  val : ∀ i x, D.G.val (r i) x ↔ C.G.val i x

theorem self_copy (C : Net n) : Copy C C id :=
  ⟨Function.injective_id, fun i => by simp only [id_eq]; cases C.G.node i <;> rfl,
    fun _ => rfl, fun _ _ => .rfl⟩

variable {C D E : Net n} {r : C.I → D.I} {s : D.I → E.I}

theorem Copy.trans (e : Copy C D r) (f : Copy D E s) : Copy C E (s ∘ r) where
  inj := f.inj.comp e.inj
  node := by
    intro i
    rw [Function.comp_apply, f.node, e.node]
    cases C.G.node i <;> rfl
  depth i := (f.depth _).trans (e.depth i)
  val i x := (f.val _ x).trans (e.val _ x)

theorem live_and {g a b : C.I} (op : C.G.node g = .meet a b)
    {H : Word n → Prop} {x : Word n} :
    Live C.G H g x ↔ somewhere H (C.G.val g) ∧ Live C.G H a x ∧ Live C.G H b x :=
  cert_and op

theorem live_or {g a b : C.I} (op : C.G.node g = .join a b)
    {H : Word n → Prop} {x : Word n} :
    Live C.G H g x ↔ somewhere H (C.G.val g) ∧ (Live C.G H a x ∨ Live C.G H b x) :=
  cert_or op

theorem choice {g a b : C.I} (op : C.G.node g = .join a b)
    {H : Word n → Prop} {x : Word n} :
    Live C.G H g x ↔ Live C.G H a x ∨ Live C.G H b x := by
  rw [live_or op]
  refine ⟨And.right,fun v => ⟨?_,v⟩⟩
  rcases v with v|v
  · obtain ⟨y,hy,t⟩ := v.kept
    exact ⟨y,hy,((C.G.orGate op).2.2 y).mpr (.inl t)⟩
  · obtain ⟨y,hy,t⟩ := v.kept
    exact ⟨y,hy,((C.G.orGate op).2.2 y).mpr (.inr t)⟩

theorem Copy.live (e : Copy C D r) (H : Word n → Prop) (x : Word n) (i : C.I) :
    Live D.G H (r i) x ↔ Live C.G H i x := by
  suffices aux : ∀ k j, C.G.depth j < k → (Live D.G H (r j) x ↔ Live C.G H j x)
    from aux _ i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro j d; omega
  | succ k ih =>
    intro j d
    have m : somewhere H (D.G.val (r j)) ↔ somewhere H (C.G.val j) := by
      simp only [somewhere, e.val]
    have mapped := e.node j
    cases op : C.G.node j with
    | source =>
      rw [op,rewire] at mapped
      exact ⟨fun c => .source op ((e.val j x).mp c.value) (m.mp c.kept),
             fun c => .source mapped ((e.val j x).mpr c.value) (m.mpr c.kept)⟩
    | meet a b =>
      rw [op,rewire] at mapped
      obtain ⟨da,db,_⟩ := C.G.andGate op
      exact (live_and (C := D) mapped).trans ((and_congr m (and_congr
        (ih a (by omega)) (ih b (by omega)))).trans (live_and (C := C) op).symm)
    | join a b =>
      rw [op,rewire] at mapped
      obtain ⟨da,db,_⟩ := C.G.orGate op
      exact (live_or (C := D) mapped).trans ((and_congr m (or_congr
        (ih a (by omega)) (ih b (by omega)))).trans (live_or (C := C) op).symm)

variable (C)

/-- The source choice here is a free zero. -/
def value : Node C.I → Word n → Prop
  | .source, _ => False
  | .meet a b, x => C.G.val a x ∧ C.G.val b x
  | .join a b, x => C.G.val a x ∨ C.G.val b x

def delay : Node C.I → ℕ
  | .source => 0
  | .meet a b | .join a b => max (C.G.depth a) (C.G.depth b) + 1

def addNode (op : Node C.I) : Option C.I → Node (Option C.I)
  | none => rewire some op
  | some i => rewire some (C.G.node i)

def addDelay (op : Node C.I) : Option C.I → ℕ
  | none => C.delay op
  | some i => C.G.depth i

def addValue (op : Node C.I) : Option C.I → Word n → Prop
  | none => C.value op
  | some i => C.G.val i

def extend (op : Node C.I) : Net n where
  I := Option C.I
  finite := inferInstance
  G :=
    { node := C.addNode op
      depth := C.addDelay op
      val := C.addValue op
      andGate := by
        rintro (_|i) a b eq
        · cases op <;> simp only [addNode, rewire, Node.meet.injEq, reduceCtorEq] at eq
          obtain ⟨rfl,rfl⟩ := eq
          simp [addDelay,delay,addValue,value]
          omega
        · cases h : C.G.node i <;>
            simp only [addNode,h,rewire,Node.meet.injEq,reduceCtorEq] at eq
          obtain ⟨rfl,rfl⟩ := eq
          exact C.G.andGate h
      orGate := by
        rintro (_|i) a b eq
        · cases op <;> simp only [addNode, rewire, Node.join.injEq, reduceCtorEq] at eq
          obtain ⟨rfl,rfl⟩ := eq
          simp [addDelay,delay,addValue,value]
          omega
        · cases h : C.G.node i <;>
            simp only [addNode,h,rewire,Node.join.injEq,reduceCtorEq] at eq
          obtain ⟨rfl,rfl⟩ := eq
          exact C.G.orGate h }
  signed := by
    rintro (_|i) eq
    · cases op <;> simp only [addNode, rewire, reduceCtorEq] at eq
      exact ⟨rfl, (none,false), fun _ => by simp [addValue,value,test]⟩
    · cases h : C.G.node i <;> simp only [addNode,h,rewire,reduceCtorEq] at eq
      exact C.signed i h

theorem copy_extend (op : Node C.I) : Copy C (C.extend op) some where
  inj := fun _ _ h => Option.some.inj h
  node _ := rfl
  depth _ := rfl
  val _ _ := .rfl

theorem extend_ands (op : Node C.I) : (C.extend op).ands = C.ands + charge false op := by
  change (∑ i : Option C.I, charge false (C.addNode op i)) = _
  simp [Fintype.sum_option, addNode, ands, add_comm]

theorem extend_ors (op : Node C.I) : (C.extend op).ors = C.ors + charge true op := by
  change (∑ i : Option C.I, charge true (C.addNode op i)) = _
  simp [Fintype.sum_option, addNode, ors, add_comm]

#print axioms Copy.live
#print axioms extend_ors

end CompactFusion.Budget.Net
