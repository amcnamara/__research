import PhysicalPnp.ClauseCubeMassCubes

/-! Exact inclusion--exclusion on the signed unions of failed clauses.
The accumulator merges equal keys, deletes zero coefficients, and omits
inconsistent intersections. The final sum uses the closed-form cardinal
of each remaining cube. -/
namespace PhysicalPnp.ClauseCubeMass

open Std.Sat

abbrev Table (n : ℕ) := List (Key n×ℤ)

def put (s : Key n) (z : ℤ) : Table n→Table n
  | []=>if z=0 then [] else [(s,z)]
  | (t,w)::rest=>if t=s then (if w+z=0 then rest else (t,w+z)::rest) else (t,w)::put s z rest

def sumWith (h : Key n→ℤ) : Table n→ℤ
  | []=>0
  | (s,z)::rest=>z*h s+sumWith h rest

theorem put_sum (h : Key n→ℤ) (s : Key n) (z : ℤ) (T : Table n) :
    sumWith h (put s z T)=sumWith h T+z*h s := by
  induction T with
  | nil=>by_cases zero:z=0 <;> simp [put,sumWith,zero]
  | cons p rest ih=>
    obtain ⟨t,w⟩:=p
    by_cases same:t=s
    · subst t;by_cases zero:w+z=0
      · simp only [put,if_pos rfl,ite_true,if_pos zero,sumWith];linear_combination -(h s)*zero
      · simp only [put,if_pos rfl,ite_true,if_neg zero,sumWith];ring
    · simp only [put,if_neg same,sumWith,ih];ring

/-- Read each old union exactly once; updates target a separate accumulator.
A consistent intersection contributes the negative of the old coefficient. -/
def subtractInto (veto : Key n) : Table n→Table n→Table n
  | [],acc=>acc
  | (s,z)::rest,acc=>
    let u:=s∪veto
    subtractInto veto rest (if Consistent u then put u (-z) acc else acc)

def step (T : Table n) (c : CNF.Clause (Fin n)) := subtractInto c.toFinset T T
def initial (n : ℕ) : Table n := [(∅,1)]
def table (F : Formula n) : Table n := F.foldl step (initial n)

private theorem subtract_sum (x : Bits n) (veto : Key n) (T acc : Table n) :
    sumWith (mark · x) (subtractInto veto T acc)=sumWith (mark · x) acc-sumWith (mark · x) T*mark veto x := by
  induction T generalizing acc with
  | nil=>simp [subtractInto,sumWith]
  | cons p rest ih=>
    obtain ⟨s,z⟩:=p
    by_cases ok : Consistent (s∪veto)
    · simp only [subtractInto,if_pos ok,ih,put_sum,sumWith,mark_union];ring
    · have empty:=mark_impossible (s∪veto) ok x
      rw [mark_union] at empty
      simp only [subtractInto,if_neg ok,ih,sumWith]
      linear_combination z*empty

theorem step_value (T : Table n) (c : CNF.Clause (Fin n)) (x : Bits n) :
    sumWith (mark · x) (step T c)=if c.eval x then sumWith (mark · x) T else 0 := by
  rw [step,subtract_sum]
  cases bit:c.eval x <;> simp [mark,clause_false,bit]

private theorem fold_value (F : Formula n) (x : Bits n) (T : Table n) :
    sumWith (mark · x) (F.foldl step T)=if F.eval x then sumWith (mark · x) T else 0 := by
  induction F generalizing T with
  | nil=>rfl
  | cons c cs ih=>rw [List.foldl_cons,ih,step_value,CNF.eval_cons];cases c.eval x <;> cases CNF.eval x cs <;> rfl

theorem pointwise (F : Formula n) (x : Bits n) :
    sumWith (mark · x) (table F)=if F.eval x then 1 else 0 := by
  rw [table,fold_value]
  simp [initial,sumWith,mark,Allows]

private theorem exchange (T : Table n) :
    ∑x : Bits n,sumWith (mark · x) T=sumWith (fun s=>(volume s:ℤ)) T := by
  induction T with
  | nil=>simp [sumWith]
  | cons p rest ih=>
    obtain ⟨s,z⟩:=p
    simp only [sumWith,Finset.sum_add_distrib,←Finset.mul_sum,volume_sum,ih]

def count (F : Formula n) := (sumWith (fun s=>(volume s:ℤ)) (table F)).toNat

theorem integer_count (F : Formula n) :
    sumWith (fun s=>(volume s:ℤ)) (table F)=(Fintype.card {x : Bits n // F.eval x=true}:ℤ) := by
  rw [←exchange]
  simp [pointwise,Fintype.card_subtype]

theorem count_eq (F : Formula n) : count F=Fintype.card {x : Bits n // F.eval x=true} := by
  rw [count,integer_count,Int.toNat_natCast]

end PhysicalPnp.ClauseCubeMass
