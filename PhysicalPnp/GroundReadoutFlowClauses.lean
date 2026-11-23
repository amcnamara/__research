import PhysicalPnp.GroundReadoutFlow
import PhysicalPnp.GroundReadoutBinary

/-! Emit the source and sink pins, one implication per directed residual record,
and one forbidden-pair clause for each false row of each two-spin readout. The
same spin can be used by any number of readouts, including twice in one. -/
namespace PhysicalPnp.GroundReadoutFlow

open SignedCutFlow (Digraph Side Flow residualTail residualHead solve)
open GroundReadoutBinary (Clause clause holds)

structure Readout (n : ℕ) where
  left : Fin n
  right : Fin n
  table : Vector Bool 4
  deriving Repr,DecidableEq

private def slot (u v : Bool) : Fin 4 := if u then (if v then 3 else 2) else (if v then 1 else 0)

def accept (g : Readout n) (u v : Bool) := g.table[(slot u v).val]
def Observed (goals : List (Readout n)) (x : Side n) :=
  ∀g∈goals,accept g (x g.left) (x g.right)=true

private def rows : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
private theorem row_mem : ∀u v : Bool,(u,v)∈rows := by decide

def forbidden (g : Readout n) (p : Bool × Bool) : Clause n := ((g.left,!p.1),(g.right,!p.2))

def conditions (g : Readout n) : List (Clause n) :=
  (rows.filter (fun p=> !(accept g p.1 p.2))).map (forbidden g)

private theorem forbids (g : Readout n) (p : Bool × Bool) (x : Side n) :
    clause (forbidden g p) x=true ↔ ¬(x g.left=p.1 ∧ x g.right=p.2) := by
  have h : ∀a b c d : Bool,((a == !c) || (b == !d))=true ↔ ¬(a=c ∧ b=d) := by decide
  exact h _ _ _ _

theorem conditions_spec (g : Readout n) (x : Side n) :
    holds (conditions g) x ↔ accept g (x g.left) (x g.right)=true := by
  constructor
  · intro good
    by_contra bad
    have neg : accept g (x g.left) (x g.right)=false := Bool.eq_false_iff.mpr bad
    have hit : (x g.left,x g.right)∈rows.filter (fun p=> !(accept g p.1 p.2)) :=
      List.mem_filter.mpr ⟨row_mem _ _,by simp [neg]⟩
    exact (forbids _ _ _).mp (good _ (List.mem_map_of_mem hit)) ⟨rfl,rfl⟩
  · intro good c mem
    obtain ⟨p,hit,rfl⟩ := List.mem_map.mp mem
    have bad := (List.mem_filter.mp hit).2
    apply (forbids g p x).mpr
    rintro ⟨l,r⟩
    simp [←l,←r,good] at bad

theorem count_conditions (g : Readout n) : (conditions g).length≤4 := by
  rw [conditions,List.length_map]
  exact List.length_filter_le _ _

def pin (v : Fin n) (b : Bool) : Clause n := ((v,b),(v,b))
def implication (u v : Fin n) : Clause n := ((u,false),(v,true))

def residualClauses (G : Digraph n m) (f : Flow m) : List (Clause n) :=
  List.ofFn (fun e=>implication (residualTail G f e) (residualHead G f e))

theorem residual_spec (G : Digraph n m) (f : Flow m) (x : Side n) :
    holds (residualClauses G f) x ↔ SignedCutFlow.Closed G f x := by
  have impl (u v : Fin n) : clause (implication u v) x=true ↔ (x u=true → x v=true) := by
    cases a : x u <;> cases b : x v <;> simp [clause,implication,a,b]
  simp [residualClauses,holds,SignedCutFlow.Closed,impl]

def program (G : Digraph n m) (s t : Fin n) (goals : List (Readout n)) : List (Clause n) :=
  pin s true :: pin t false :: (residualClauses G (solve G s t).flow ++ goals.flatMap conditions)

private theorem append_spec (a b : List (Clause n)) (x : Side n) :
    holds (a++b) x ↔ holds a x ∧ holds b x := by
  constructor
  · intro h
    exact ⟨fun c mem=>h c (List.mem_append.mpr (Or.inl mem)),fun c mem=>h c (List.mem_append.mpr (Or.inr mem))⟩
  · rintro ⟨l,r⟩ c mem
    exact (List.mem_append.mp mem).elim (l c) (r c)

private theorem observed_spec (goals : List (Readout n)) (x : Side n) :
    holds (goals.flatMap conditions) x ↔ Observed goals x := by
  induction goals with
  | nil => simp [Observed,holds]
  | cons g gs ih => simp [List.flatMap_cons,append_spec,conditions_spec,ih,Observed]

theorem program_spec (G : Digraph n m) (s t : Fin n) (ne : s≠t) (goals : List (Readout n)) (x : Side n) :
    holds (program G s t goals) x ↔ Minimum G s t x ∧ Observed goals x := by
  have cons (c : Clause n) (cs) : holds (c::cs) x ↔ clause c x=true ∧ holds cs x := by simp [holds]
  have set (v : Fin n) (b : Bool) : clause (pin v b) x=true ↔ x v=b := by simp [clause,pin]
  simp only [program,cons,set,append_spec,residual_spec,observed_spec,minimum_iff G s t ne,and_assoc]

theorem program_length (G : Digraph n m) (s t : Fin n) (goals : List (Readout n)) :
    (program G s t goals).length≤m+2+4*goals.length := by
  have many : (goals.flatMap conditions).length≤4*goals.length := by
    induction goals with
    | nil => simp
    | cons g gs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have := count_conditions g
      omega
  simp only [program,residualClauses,List.length_cons,List.length_append,List.length_ofFn]
  omega

end PhysicalPnp.GroundReadoutFlow
