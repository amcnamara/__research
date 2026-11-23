import PhysicalPnp.GroundReadoutBinary
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! Compile a binary-clause list to an eager table with four Boolean entries
per ordered pair. Projection of a Boolean pivot uses pairwise compatibility of
the allowed pivot bits, including the pivot's unary diagonal constraint. -/

namespace PhysicalPnp.GroundReadoutBinarySolver

open GroundReadoutBinary (Clause clause holds)
abbrev Spin (n : ℕ) := Fin n → Bool

structure Four where
  ff : Bool
  ft : Bool
  tf : Bool
  tt : Bool

def Four.get (t : Four) : Bool → Bool → Bool
  | false,false => t.ff
  | false,true => t.ft
  | true,false => t.tf
  | true,true => t.tt

def Four.make (f : Bool → Bool → Bool) : Four :=
  ⟨f false false,f false true,f true false,f true true⟩

@[simp] theorem Four.get_make (f : Bool → Bool → Bool) (a b : Bool) :
    (Four.make f).get a b = f a b := by cases a <;> cases b <;> rfl

structure Table (n : ℕ) where
  live : Bool
  rows : Vector (Vector Four n) n

def atPair (T : Table n) (i j : Fin n) (a b : Bool) := (T.rows[i.val][j.val]).get a b

/-- Eagerly evaluate every pair and bit combination; no entry stores a function. -/
def table (live : Bool) (f : Fin n → Fin n → Bool → Bool → Bool) : Table n :=
  ⟨live,Vector.ofFn fun i => Vector.ofFn fun j => Four.make (f i j)⟩

@[simp] theorem at_table (live : Bool) (f : Fin n → Fin n → Bool → Bool → Bool) (i j : Fin n) (a b : Bool) :
    atPair (table live f) i j a b = f i j a b := by simp [atPair,table]

def Allowed (T : Table n) (x : Spin n) := T.live=true ∧ ∀ i j,atPair T i j (x i) (x j)=true

def record (i j : Fin n) (a b : Bool) (c : Clause n) : Bool :=
  if c.1.1=i ∧ c.2.1=j then (a == c.1.2) || (b == c.2.2) else true

def compile (cs : List (Clause n)) : Table n :=
  table true fun i j a b => cs.all (record i j a b)

theorem compile_iff (cs : List (Clause n)) (x : Spin n) : Allowed (compile cs) x ↔ holds cs x := by
  constructor
  · intro h c hc
    have e := h.2 c.1.1 c.2.1
    simp only [compile,at_table,List.all_eq_true] at e
    simpa [record,clause] using e c hc
  · intro h
    refine ⟨rfl,fun i j => ?_⟩
    simp only [compile,at_table,List.all_eq_true]
    intro c hc
    by_cases pos : c.1.1=i ∧ c.2.1=j
    · obtain ⟨rfl,rfl⟩ := pos
      simpa [record,clause] using h c hc
    · simp [record,pos]

def diagonal (T : Table (n+1)) (b : Bool) := atPair T 0 0 b b

/-- The bit b must fit the pivot itself and both ordered edges to the specified tail value. -/
def permits (T : Table (n+1)) (i : Fin n) (a b : Bool) : Bool :=
  diagonal T b && atPair T 0 i.succ b a && atPair T i.succ 0 a b

theorem permits_iff (T : Table (n+1)) (i : Fin n) (a b : Bool) :
    permits T i a b=true ↔ diagonal T b=true ∧ atPair T 0 i.succ b a=true ∧ atPair T i.succ 0 a b=true := by
  simp [permits,and_assoc]

def both (T : Table (n+1)) (i j : Fin n) (a c b : Bool) : Bool :=
  permits T i a b && permits T j c b

def cell (T : Table (n+1)) (i j : Fin n) (a c : Bool) : Bool :=
  atPair T i.succ j.succ a c && (both T i j a c false || both T i j a c true)

def forget (T : Table (n+1)) : Table n := table (T.live && (diagonal T false || diagonal T true)) (cell T)

theorem extend_iff (T : Table (n+1)) (y : Spin n) (b : Bool) :
    Allowed T (Fin.cons b y) ↔ T.live=true ∧ diagonal T b=true ∧ (∀ i,permits T i (y i) b=true) ∧
      ∀i j,atPair T i.succ j.succ (y i) (y j)=true := by
  constructor
  · rintro ⟨live,h⟩
    have d : diagonal T b=true := h 0 0
    refine ⟨live,d,fun i => (permits_iff ..).mpr ⟨d,h 0 i.succ,h i.succ 0⟩,fun i j => h i.succ j.succ⟩
  · rintro ⟨live,d,inc,tail⟩
    refine ⟨live,?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact d
    · exact ((permits_iff ..).mp (inc _)).2.1
    · exact ((permits_iff ..).mp (inc _)).2.2
    · exact tail _ _

private theorem two_choices {A : Type*} (p : A → Bool → Prop)
    (pairs : ∀ i j,∃ b,p i b ∧ p j b) : ∃ b,∀ i,p i b := by
  classical
  by_cases h : ∀ i,p i false
  · exact ⟨false,h⟩
  · push_neg at h
    obtain ⟨i,impossible⟩ := h
    refine ⟨true,fun j => ?_⟩
    obtain ⟨b,left,right⟩ := pairs i j
    cases b
    · exact False.elim (impossible left)
    · exact right

private theorem cell_iff (T : Table (n+1)) (i j : Fin n) (a c : Bool) :
    cell T i j a c=true ↔ atPair T i.succ j.succ a c=true ∧
      ∃ b,permits T i a b=true ∧ permits T j c b=true := by
  simp [cell,both,Bool.exists_bool,or_comm]

theorem forget_iff (T : Table (n+1)) (y : Spin n) :
    Allowed (forget T) y ↔ ∃ b,Allowed T (Fin.cons b y) := by
  constructor
  · rintro ⟨live,h⟩
    change (T.live && (diagonal T false || diagonal T true))=true at live
    obtain ⟨alive,one⟩ := Bool.and_eq_true_iff.mp live
    have self : ∃ b,diagonal T b=true := by simpa [Bool.exists_bool,or_comm] using one
    have row (i j : Fin n) := (cell_iff T i j (y i) (y j)).mp (by simpa only [forget,at_table] using h i j)
    let p : Option (Fin n) → Bool → Prop
      | none,b => diagonal T b=true
      | some i,b => permits T i (y i) b=true
    have pairs (i j : Option (Fin n)) : ∃ b,p i b ∧ p j b := by
      cases i with
      | none =>
        cases j with
        | none => exact self.imp fun _ v => ⟨v,v⟩
        | some j =>
          obtain ⟨b,v,_⟩ := (row j j).2
          exact ⟨b,((permits_iff ..).mp v).1,v⟩
      | some i =>
        cases j with
        | none =>
          obtain ⟨b,v,_⟩ := (row i i).2
          exact ⟨b,v,((permits_iff ..).mp v).1⟩
        | some j => exact (row i j).2
    obtain ⟨b,ok⟩ := two_choices p pairs
    exact ⟨b,(extend_iff T y b).mpr ⟨alive,ok none,fun i=>ok (some i),fun i j=>(row i j).1⟩⟩
  · rintro ⟨b,h⟩
    obtain ⟨live,d,permit,tail⟩ := (extend_iff T y b).mp h
    refine ⟨?_,fun i j => ?_⟩
    · change (T.live && (diagonal T false || diagonal T true))=true
      cases b <;> simp [live,d]
    · rw [forget,at_table]
      exact (cell_iff ..).mpr ⟨tail i j,b,permit i,permit j⟩

end PhysicalPnp.GroundReadoutBinarySolver
