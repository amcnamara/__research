/-!
A derivative plane over F₂ is written with the chosen coefficient first.
The exceptional row is the guard of the earliest coordinate occurring in
a guard form or in the fixed factor of the extra row. Among the other rows,
only the prefix and the extra row can have first bit one. Their labels are
distinct. This file checks the projection argument on such column arrays.
-/
namespace ThreeBitsForAGuardPlane

abbrev Pair := Bool × Bool

def plus (a b : Pair) : Pair := (a.1 ^^ b.1, a.2 ^^ b.2)

variable {I V : Type}

structure Columns (I V : Type) where
  pivot : I
  rest : List I
  rows : ∀ i, i = pivot ∨ i ∈ rest
  value : V → I → Pair
  sum : V → V → V
  linear : ∀ u v i, value (sum u v) i = plus (value u i) (value v i)
  /-- A column contained in the vertical line must be zero. -/
  noLine : ∀ u, (∀ i, (value u i).1 = false) → ∀ i, value u i = (false,false)
  /-- The two possible labels with first bit one have at most one position each. -/
  distinct : ∀ u v i j, i ∈ rest → j ∈ rest →
    (value u i).1 = true → value u i = value v j → i = j

variable (C : Columns I V)

def seen (u : V) (b : Bool) := C.rest.any fun i => C.value u i == (true,b)

def code (u : V) : Bool × Pair :=
  ((C.value u C.pivot).1, seen C u false, seen C u true)

theorem seen_same {u v : V} (h : code C u = code C v) (b : Bool) :
    seen C u b = seen C v b := by
  cases b
  · exact congrArg (fun p => p.2.1) h
  · exact congrArg (fun p => p.2.2) h

theorem carries {u v : V} (h : code C u = code C v) (i : I)
    (a : (C.value u i).1 = true) : (C.value v i).1 = true := by
  rcases C.rows i with rfl | hi
  · exact (congrArg Prod.fst h).symm.trans a
  have hit : seen C u (C.value u i).2 = true := by
    apply List.any_eq_true.mpr
    refine ⟨i,hi,beq_iff_eq.mpr ?_⟩
    exact Prod.ext a rfl
  rw [seen_same C h] at hit
  obtain ⟨j,hj,hval⟩ := List.any_eq_true.mp hit
  have same : C.value u i = C.value v j :=
    (show C.value u i = (true,(C.value u i).2) from Prod.ext a rfl).trans
      (beq_iff_eq.mp hval).symm
  have ij := C.distinct u v i j hi hj a same
  rw [← ij] at same
  exact (congrArg Prod.fst same).symm.trans a

/-- Three bits determine the entire column, including every unrecorded bit. -/
theorem three_bits {u v : V} (h : code C u = code C v) (i : I) :
    C.value u i = C.value v i := by
  have lost : ∀ j, (C.value (C.sum u v) j).1 = false := by
    intro j
    rw [C.linear]
    have f := carries C h j
    have g := carries C h.symm j
    change ((C.value u j).1 ^^ (C.value v j).1) = false
    cases h1 : (C.value u j).1 <;> cases h2 : (C.value v j).1
    · rfl
    · exact False.elim (Bool.false_ne_true (h1.symm.trans (g h2)))
    · exact False.elim (Bool.false_ne_true (h2.symm.trans (f h1)))
    · rfl
  have z := C.noLine _ lost i
  rw [C.linear] at z
  have cancel : ∀ a b : Pair, plus a b = (false,false) → a = b := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact cancel _ _ z

/-- A period is a shift leaving every row unchanged. -/
def Period (u : V) : Prop := ∀ i, C.value u i = (false,false)

theorem same_period {u v : V} (h : code C u = code C v) :
    Period C (C.sum u v) := by
  intro i
  rw [C.linear, three_bits C h i]
  have cancel : ∀ p : Pair, plus p p = (false,false) := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;> rfl
  exact cancel _

private theorem fit (vs : List V)
    (diff : vs.Pairwise (fun x y => ¬ Period C (C.sum x y)))
    (slots : List (Bool × Pair))
    (inside : ∀ v ∈ vs, code C v ∈ slots) : vs.length ≤ slots.length := by
  induction vs generalizing slots with
  | nil => exact Nat.zero_le _
  | cons u tail ih =>
    obtain ⟨ne,apart⟩ := List.pairwise_cons.mp diff
    have member := inside u List.mem_cons_self
    have room : 0 < slots.length := List.length_pos_of_mem member
    have rest : ∀ v ∈ tail, code C v ∈ slots.erase (code C u) := by
      intro v hv
      have d : code C v ≠ code C u := fun e => ne v hv (same_period C e.symm)
      exact (List.mem_erase_of_ne d).mpr (inside v (List.mem_cons_of_mem u hv))
    have h := ih apart _ rest
    rw [List.length_erase_of_mem member] at h
    rw [List.length_cons]
    exact Nat.le_trans (Nat.add_le_add_right h 1) (Nat.le_of_eq (Nat.sub_add_cancel room))

def allCodes : List (Bool × Pair) :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

/-- One representative per difference column, including the zero column. -/
theorem at_most_eight (vs : List V)
    (diff : vs.Pairwise (fun x y => ¬ Period C (C.sum x y))) :
    vs.length ≤ 8 := by
  apply fit C vs diff allCodes
  intro v _
  obtain ⟨a,b,c⟩ := code C v
  cases a <;> cases b <;> cases c <;> decide

#print axioms three_bits
#print axioms same_period
#print axioms at_most_eight
end ThreeBitsForAGuardPlane
