import PhysicalPnp.FixedProgramAccess

/-! A disjunction of explicitly addressed conjunctions on the fixed processor.
Both the input bits and a truth table can be ordinary work-tape data. Only
the public addresses enter the instruction schedule. -/
namespace PhysicalPnp.FixedProgram

def andReads (args : List I) : List (Access I) := args.map (fun i=>⟨i,.band⟩)

theorem andReads_eval [DecidableEq I] (args : List I) (r : Bool) (v : I→Bool) :
    evaluate (andReads args) ⟨r,v⟩=⟨r && args.all v,v⟩ := by
  induction args generalizing r with
  | nil => simp [andReads,evaluate]
  | cons a args ih =>
    change evaluate (andReads args) (applyAccess ⟨r,v⟩ ⟨a,.band⟩)=_
    simp [applyAccess,Op.result,Op.writes,Function.update_eq_self,ih,Bool.and_assoc]

def arm (dst : I) (args : List I) : List (Access I) :=
  [⟨dst,.setTo true⟩] ++ andReads args ++ [⟨dst,.bor⟩,⟨dst,.store⟩]

theorem arm_eval [DecidableEq I] (dst : I) (args : List I) (b : Bank I) :
    evaluate (arm dst args) b =
      ⟨args.all b.mem || b.mem dst,Function.update b.mem dst (args.all b.mem || b.mem dst)⟩ := by
  rw [arm,evaluate_append,evaluate_append]
  have first : evaluate [⟨dst,.setTo true⟩] b=⟨true,b.mem⟩ := by
    simp [evaluate,applyAccess,Op.result,Op.writes,Function.update_eq_self]
  rw [first,andReads_eval]
  simp [evaluate,applyAccess,Op.result,Op.writes,Function.update_eq_self]

structure Equation (I : Type) where
  dst : I
  rows : List (List I)

def Equation.value (a : Equation I) (v : I→Bool) : Bool := a.rows.any (fun row => row.all v)

def Equation.code (a : Equation I) : List (Access I) :=
  [⟨a.dst,.setTo false⟩,⟨a.dst,.store⟩] ++ a.rows.flatMap (arm a.dst)

private theorem all_update [DecidableEq I] (dst : I) (row : List I) (v : I→Bool)
    (val : Bool) (fresh : dst∉row) : row.all (Function.update v dst val)=row.all v := by
  induction row with
  | nil => rfl
  | cons i row ih =>
    have different : i≠dst := by rintro rfl; simp at fresh
    simp only [List.all_cons,Function.update_of_ne different,ih (fun h=>fresh (by simp [h]))]

private theorem arms_eval [DecidableEq I] (dst : I) (rows : List (List I)) (v : I→Bool)
    (current : Bool) (fresh : ∀row∈rows,dst∉row) :
    evaluate (rows.flatMap (arm dst)) ⟨current,Function.update v dst current⟩ =
      let value := current || rows.any (fun row => row.all v)
      ⟨value,Function.update v dst value⟩ := by
  induction rows generalizing current with
  | nil => simp [evaluate]
  | cons row rows ih =>
    rw [List.flatMap_cons,evaluate_append,arm_eval]
    simp only [all_update dst row v current (fresh row (by simp)),
      Function.update_self,Function.update_idem]
    rw [ih _ (fun t ht => fresh t (by simp [ht]))]
    simp [Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]

theorem Equation.correct [DecidableEq I] (a : Equation I) (b : Bank I)
    (fresh : ∀row∈a.rows,a.dst∉row) :
    evaluate a.code b=⟨a.value b.mem,Function.update b.mem a.dst (a.value b.mem)⟩ := by
  rw [Equation.code,evaluate_append]
  have initial : evaluate [⟨a.dst,.setTo false⟩,⟨a.dst,.store⟩] b =
      ⟨false,Function.update b.mem a.dst false⟩ := by
    simp [evaluate,applyAccess,Op.result,Op.writes,Function.update_eq_self]
  rw [initial,arms_eval _ _ _ _ fresh]
  simp [Equation.value]

theorem Equation.cost (a : Equation I) (w : ℕ) (bounded : ∀row∈a.rows,row.length≤w) :
    a.code.length≤2+(w+3)*a.rows.length := by
  have short (dst : I) (rows : List (List I)) (h : ∀row∈rows,row.length≤w) :
      (rows.flatMap (arm dst)).length≤(w+3)*rows.length := by
    induction rows with
    | nil => simp
    | cons row rows ih =>
      have rest:=ih (fun u hu=>h u (by simp [hu]))
      have first:=h row (by simp)
      simp only [List.flatMap_cons,List.length_append,arm,andReads,List.length_cons,List.length_nil,
        List.length_map,Nat.mul_succ]
      omega
  rw [Equation.code,List.length_append]
  exact Nat.add_le_add_left (short a.dst a.rows bounded) 2

end PhysicalPnp.FixedProgram
