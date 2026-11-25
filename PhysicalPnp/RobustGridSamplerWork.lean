import PhysicalPnp.RobustGridSampler

/-! A metered version of the finite search. Counts calls to the rational
vector evaluator and scalar threshold comparisons through both short circuits.
The caller can supply a separate work charge for the evaluation of each
vector. The theorem does not assign unit bit-cost to rational arithmetic. -/
namespace PhysicalPnp.RobustGridSampler.Work

structure Measured (α : Type) where
  value : α
  work : ℕ
  deriving Repr

def threshold (v : Vector ℚ c) : List (Fin c)→Measured Bool
  | []=>⟨true,0⟩
  | i::is=>if |v.get i|≤1/2 then
      let rest:=threshold v is;⟨rest.value,1+rest.work⟩
    else ⟨false,1⟩

theorem threshold_value (v : Vector ℚ c) (is : List (Fin c)) :
    (threshold v is).value=is.all (fun i=>decide (|v.get i|≤1/2)) := by
  induction is with
  | nil=>rfl
  | cons i is ih=>by_cases small:|v.get i|≤1/2 <;> simp [-one_div,threshold,small,ih]

theorem threshold_work (v : Vector ℚ c) (is : List (Fin c)) : (threshold v is).work ≤ is.length := by
  induction is with
  | nil=>rfl
  | cons i is ih=>
    by_cases small:|v.get i|≤1/2
    · simpa only [threshold,if_pos small,List.length_cons,Nat.add_comm 1] using Nat.succ_le_succ ih
    · simp [-one_div,threshold,small]

structure Result (d m : ℕ) where
  value : Option (Ordinal d m)
  calls : ℕ
  comparisons : ℕ
  evaluation : ℕ
  deriving Repr

def scan (A : Grid d m→Measured (Vector ℚ c)) : List (Ordinal d m)→Result d m
  | []=>⟨none,0,0,0⟩
  | j::js=>
    let sample:=A (vertex j)
    let bit:=threshold sample.value (List.finRange c)
    if bit.value then ⟨some j,1,bit.work,sample.work⟩ else
      let later:=scan A js
      ⟨later.value,1+later.calls,bit.work+later.comparisons,sample.work+later.evaluation⟩

def report (A : Grid d m→Measured (Vector ℚ c)) := scan A (List.finRange ((m+1)^d))

private theorem scan_value (A : Grid d m→Measured (Vector ℚ c)) (js : List (Ordinal d m)) :
    (scan A js).value=js.find? (fun j=>pass (A (vertex j)).value) := by
  induction js with
  | nil=>rfl
  | cons j js ih=>
    have eq : (threshold (A (vertex j)).value (List.finRange c)).value=pass (A (vertex j)).value:=threshold_value _ _
    rw [scan,eq,List.find?_cons]
    cases h:pass (A (vertex j)).value <;> simp [ih]

theorem value (A : Grid d m→Measured (Vector ℚ c)) : (report A).value=find (fun q=>(A q).value) :=
  scan_value A _

private theorem scan_bound (A : Grid d m→Measured (Vector ℚ c)) (B : ℕ) (hb : ∀q,(A q).work≤B) (js : List (Ordinal d m)) :
    (scan A js).calls≤js.length ∧ (scan A js).comparisons≤(scan A js).calls*c ∧
    (scan A js).evaluation≤(scan A js).calls*B := by
  induction js with
  | nil=>simp [scan]
  | cons j js ih=>
    obtain ⟨calls,cmp,ev⟩:=ih
    have small:=threshold_work (A (vertex j)).value (List.finRange c)
    simp only [List.length_finRange] at small
    have part:=hb (vertex j)
    cases h:(threshold (A (vertex j)).value (List.finRange c)).value <;>
      simp [scan,h,Nat.add_mul] <;> omega

theorem work (A : Grid d m→Measured (Vector ℚ c)) (B : ℕ) (hb : ∀q,(A q).work≤B) :
    (report A).calls≤(m+1)^d ∧ (report A).comparisons≤(report A).calls*c ∧
    (report A).evaluation≤(report A).calls*B := by
  simpa [report] using scan_bound A B hb (List.finRange ((m+1)^d))

end PhysicalPnp.RobustGridSampler.Work
