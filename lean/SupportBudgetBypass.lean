import SupportBudgetBoundary

/-!
Build an actual network with one less OR for each bypass. Replace the vacated
gate names by free zero sources and redirect every reference to the surviving
input, following chains of replacements all the way through. The old and new
truth tables can differ at an omitted signal shared by two parts of the DAG.
-/

namespace CompactFusion.Budget.Net

open ProofTree
open scoped Classical
noncomputable section

variable {n : ℕ} (C : Net n) (Y : Word n → Prop) (B : Finset C.I)

def revised (x : Word n) (i : C.I) : Prop :=
  match _op : C.G.node i with
  | .source => C.G.val i x
  | .meet a b => revised x a ∧ revised x b
  | .join a b =>
    (¬C.cut Y B i a ∧ revised x a) ∨ (¬C.cut Y B i b ∧ revised x b)
termination_by C.G.depth i
decreasing_by
  · exact (C.G.andGate _op).1
  · exact (C.G.andGate _op).2.1
  · exact (C.G.orGate _op).1
  · exact (C.G.orGate _op).2.1

theorem revised_spec (x : Word n) :
    Bypassed C.G x (C.cut Y B) (C.revised Y B x) where
  source i op := by rw [revised]; split <;> simp_all
  meet i a b op := by rw [revised]; split <;> simp_all
  join i a b op := by rw [revised]; split <;> simp_all

theorem agrees (dark : C.Dark Y B) {y : Word n} (hy : Y y) :
    ∀ i, C.revised Y B y i ↔ C.G.val i y := by
  have v := C.revised_spec Y B y
  refine C.descend ?_
  intro i ih
  cases op : C.G.node i with
  | source => exact v.source i op
  | meet a b =>
    obtain ⟨da,db,e⟩ := C.G.andGate op
    rw [v.meet i a b op,ih a da,ih b db,e y]
  | join a b =>
    obtain ⟨da,db,e⟩ := C.G.orGate op
    have keep (j) : (¬C.cut Y B i j ∧ C.G.val j y) ↔ C.G.val j y :=
      ⟨And.right,fun h => ⟨fun t => dark j t.2 ⟨y,hy,h⟩,h⟩⟩
    rw [v.join i a b op,ih a da,ih b db,keep,keep,e y]

theorem bypass_value (dark : C.Dark Y B) (x : Word n) {i j k : C.I}
    (h : C.plan Y B i = some (j,k)) : C.revised Y B x i ↔ C.revised Y B x k := by
  obtain ⟨op,cj,ck⟩ := C.plan_on Y B dark h
  have v := C.revised_spec Y B x
  rcases op with e|e <;> simp [v.join _ _ _ e,cj,ck]

variable (dark : C.Dark Y B)

def wire (dark : C.Dark Y B) (i : C.I) : C.I :=
  match _h : C.plan Y B i with
  | none => i
  | some (_,k) => wire dark k
termination_by C.G.depth i
decreasing_by exact C.earlier Y B dark _h

theorem wire_on {i j k : C.I} (h : C.plan Y B i = some (j,k)) :
    C.wire Y B dark i = C.wire Y B dark k := by
  rw [wire]
  split <;> simp_all

theorem wire_off {i : C.I} (h : C.plan Y B i = none) :
    C.wire Y B dark i = i := by
  rw [wire]
  split <;> simp_all

theorem stops : ∀ i, C.plan Y B (C.wire Y B dark i) = none ∧
    C.G.depth (C.wire Y B dark i) ≤ C.G.depth i ∧
    ∀ x, C.revised Y B x (C.wire Y B dark i) ↔ C.revised Y B x i := by
  refine C.descend ?_
  intro i ih
  cases h : C.plan Y B i with
  | none => simp [C.wire_off Y B dark h,h]
  | some p =>
    obtain ⟨j,k⟩ := p
    have d := C.earlier Y B dark h
    obtain ⟨a,b,c⟩ := ih k d
    rw [C.wire_on Y B dark h]
    exact ⟨a,b.trans d.le,fun x => (c x).trans (C.bypass_value Y B dark x h).symm⟩

def newNode (i : C.I) : Node C.I :=
  if C.plan Y B i = none then rewire (C.wire Y B dark) (C.G.node i) else .source

def newDepth (i : C.I) : ℕ :=
  if C.plan Y B i = none then C.G.depth i else 0

def newVal (i : C.I) (x : Word n) : Prop :=
  C.plan Y B i = none ∧ C.revised Y B x i

theorem mapped_value (i : C.I) (x : Word n) :
    C.newVal Y B (C.wire Y B dark i) x ↔ C.revised Y B x i := by
  obtain ⟨h,_,v⟩ := C.stops Y B dark i
  exact ⟨fun p => (v x).mp p.2,fun t => ⟨h,(v x).mpr t⟩⟩

theorem mapped_depth (i : C.I) :
    C.newDepth Y B (C.wire Y B dark i) ≤ C.G.depth i := by
  obtain ⟨h,d,_⟩ := C.stops Y B dark i
  rwa [newDepth, if_pos h]

def reduced : Net n where
  I := C.I
  finite := C.finite
  G :=
    { node := C.newNode Y B dark
      depth := C.newDepth Y B
      val := C.newVal Y B
      andGate := by
        intro i a b eq
        by_cases h : C.plan Y B i = none
        · cases op : C.G.node i <;>
            simp only [newNode,h,ite_true,op,rewire,Node.meet.injEq,reduceCtorEq] at eq
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨da,db,_⟩ := C.G.andGate op
          rw [show C.newDepth Y B i = C.G.depth i by simp [newDepth,h]]
          refine ⟨lt_of_le_of_lt (C.mapped_depth Y B dark _) da,
            lt_of_le_of_lt (C.mapped_depth Y B dark _) db,?_⟩
          intro x
          rw [C.mapped_value Y B dark,C.mapped_value Y B dark,newVal,
            (C.revised_spec Y B x).meet _ _ _ op]
          simp only [h,true_and]
        · simp [newNode,h] at eq
      orGate := by
        intro i a b eq
        by_cases h : C.plan Y B i = none
        · cases op : C.G.node i <;>
            simp only [newNode,h,ite_true,op,rewire,Node.join.injEq,reduceCtorEq] at eq
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨da,db,_⟩ := C.G.orGate op
          obtain ⟨ca,cb⟩ := C.plan_off Y B op h
          rw [show C.newDepth Y B i = C.G.depth i by simp [newDepth,h]]
          refine ⟨lt_of_le_of_lt (C.mapped_depth Y B dark _) da,
            lt_of_le_of_lt (C.mapped_depth Y B dark _) db,?_⟩
          intro x
          rw [C.mapped_value Y B dark,C.mapped_value Y B dark,newVal,
            (C.revised_spec Y B x).join _ _ _ op]
          simp [h,ca,cb]
        · simp [newNode,h] at eq }
  signed := by
    intro i eq
    by_cases h : C.plan Y B i = none
    · cases op : C.G.node i <;> simp only [newNode,h,ite_true,op,rewire,reduceCtorEq] at eq
      obtain ⟨d,p,t⟩ := C.signed i op
      refine ⟨by simp [newDepth,h,d],p,?_⟩
      intro x
      simp [newVal,h,(C.revised_spec Y B x).source _ op,t]
    · exact ⟨by simp [newDepth,h],(none,false),fun x => by simp [test,newVal,h]⟩

theorem delay_wire (i : C.I) :
    (C.reduced Y B dark).G.depth (C.wire Y B dark i) ≤ C.G.depth i :=
  C.mapped_depth Y B dark i

theorem eval_wire (i : C.I) (x : Word n) :
    (C.reduced Y B dark).G.val (C.wire Y B dark i) x ↔ C.revised Y B x i :=
  C.mapped_value Y B dark i x

theorem wire_node {i : C.I} (h : C.plan Y B i = none) :
    (C.reduced Y B dark).G.node (C.wire Y B dark i) =
    rewire (C.wire Y B dark) (C.G.node i) := by
  change C.newNode Y B dark _ = _
  rw [C.wire_off Y B dark h, newNode, if_pos h]

theorem reduced_ands : (C.reduced Y B dark).ands = C.ands := by
  change (∑ i : C.I, charge false (C.newNode Y B dark i)) = ∑ i, charge false (C.G.node i)
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : C.plan Y B i = none
  · simp [newNode,h]
  · cases op : C.G.node i <;> simp [newNode,h,op,charge]
    simp [plan,op] at h

theorem reduced_ors : (C.reduced Y B dark).ors + (C.bypass Y B).card = C.ors := by
  change (∑ i : C.I, charge true (C.newNode Y B dark i)) + _ = ∑ i, charge true (C.G.node i)
  rw [bypass,Finset.card_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : C.plan Y B i = none
  · simp [newNode,h]
  · cases hp : C.plan Y B i with
    | none => contradiction
    | some p =>
      obtain ⟨j,k⟩ := p
      rcases (C.plan_on Y B dark hp).1 with op|op <;> simp [newNode,h,op,charge]

#print axioms reduced_ands
#print axioms reduced_ors

theorem choice_wire (H : Word n → Prop) (x : Word n) {i a b}
    (op : C.G.node i = .join a b) :
    Live (C.reduced Y B dark).G H (C.wire Y B dark i) x ↔
    (¬ C.cut Y B i a ∧ Live (C.reduced Y B dark).G H (C.wire Y B dark a) x) ∨
    (¬ C.cut Y B i b ∧ Live (C.reduced Y B dark).G H (C.wire Y B dark b) x) := by
  cases p : C.plan Y B i with
  | none =>
    have t := C.wire_node Y B dark p
    rw [op,rewire] at t
    obtain ⟨l,r⟩ := C.plan_off Y B op p
    simp [choice t,l,r]
  | some v =>
    obtain ⟨j,k⟩ := v
    obtain ⟨eq,cj,ck⟩ := C.plan_on Y B dark p
    rw [C.wire_on Y B dark p]
    rcases eq with h|h <;> rw [op] at h <;> cases h <;> simp [cj,ck]

/-- No supporting list needs to change, even when it omits many negatives. -/
theorem residual (H : Word n → Prop) (sub : ∀ x, H x → Y x) (x : Word n)
    {i : C.I} (hi : C.kept Y B i) :
    Live (C.reduced Y B dark).G H (C.wire Y B dark i) x ↔ Live C.G H i x := by
  have marked (j) :
      somewhere H ((C.reduced Y B dark).G.val (C.wire Y B dark j)) ↔
      somewhere H (C.G.val j) := by
    constructor
    · rintro ⟨y,h,v⟩
      exact ⟨y,h,(C.agrees Y B dark (sub y h) j).mp ((C.eval_wire Y B dark j y).mp v)⟩
    · rintro ⟨y,h,v⟩
      exact ⟨y,h,(C.eval_wire Y B dark j y).mpr ((C.agrees Y B dark (sub y h) j).mpr v)⟩
  apply (C.upper Y B dark).same_support (x := x) sub
    (w := fun j => Live (C.reduced Y B dark).G H (C.wire Y B dark j) x) _ i hi
  constructor
  · intro j _ op
    have t := C.wire_node Y B dark (i := j) (by simp [plan,op])
    rw [op,rewire] at t
    have v := (C.eval_wire Y B dark j x).trans ((C.revised_spec Y B x).source j op)
    exact ⟨fun p => ⟨v.mp p.value, (marked j).mp p.kept⟩,fun ⟨p,h⟩ =>
      .source t (v.mpr p) ((marked j).mpr h)⟩
  · intro j a b _ op
    have t := C.wire_node Y B dark (i := j) (by simp [plan,op])
    rw [op,rewire] at t
    rw [live_and t,marked]
  · intro j a b hj op
    obtain ⟨l,r⟩ := C.routed Y B dark hj op
    rw [C.choice_wire Y B dark H x op,l,r]

#print axioms residual

end
end CompactFusion.Budget.Net
