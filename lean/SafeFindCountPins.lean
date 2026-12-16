import SafeFindSafeShell

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def holes (s : Lineup) := (s.filter fun t => t.2.2.2.2.isNone).length

theorem mapped {T : Type} [Inhabited T] (l : List T) :
    (List.range l.length).map (entry l) = l := by
  apply ext (by simp)
  intro i hi
  exact tab_entry _ (by simpa using hi)

theorem num_pegs (s : Lineup) : (pegs s).length+holes s=s.length := by
  have sum : (pegs s).length=(s.map (fun y => y.2.2.2.2.toList.length)).sum := by
    rw [pegs,List.length_flatMap]
    conv => rhs; arg 1; arg 2; rw [←mapped s]
    simp only [List.map_map,Function.comp_def,pins,List.length_map]
  rw [sum]
  clear sum
  induction s with
  | nil => rfl
  | cons x l ih =>
    unfold holes at *
    cases h : x.2.2.2.2 <;> simp [List.filter_cons,h] <;> omega

@[simp] theorem holes_append (s r : Lineup) : holes (s++r)=holes s+holes r := by
  simp [holes]

@[simp] theorem holes_hold (l : List Column) : holes (hold l)=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

@[simp] theorem holes_quiet (n : ℕ) : holes (quiet n)=0 := by
  have eq : quiet n=hold (pads n) := by simp [quiet,hold,pads]
  rw [eq,holes_hold]

theorem holes_flat (l : List ℕ) (f : ℕ → Lineup) (d : ℕ) (a : ∀ i, holes (f i)=d) :
    holes (l.flatMap f)=d*l.length := by
  induction l with
  | nil => simp [holes]
  | cons i l ih => rw [List.flatMap_cons,holes_append,a,ih,List.length_cons,Nat.mul_succ,
      Nat.add_comm]

theorem holes_one (k b : ℕ) (r : Row) (f : Bool) : holes (one k b r f) = 5*b := by
  have a := holes_flat (List.range b) (fun i => trackA r.1 (enabled r i)) 2 (fun _ => rfl)
  have d := holes_flat (List.range b) (fun _ => trackB r.1) 2 (fun _ => rfl)
  have c := holes_flat (List.range b) (fun _ => trackC) 1 (fun _ => rfl)
  simp only [one,planA,planB,planC,header,enter,leave,holes_append,holes_hold,
    holes_quiet,a,d,c,List.length_range]
  omega

theorem holes_rows (k b : ℕ) (f : Bool) (rs : Matrix) :
    holes (rows k b f rs)=5*b*rs.length := by
  induction rs generalizing f with
  | nil => simp [holes,rows]
  | cons r rs ih =>
    rw [rows,holes_append,holes_one,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

def plans (a l : ℕ) (p : Source) := rows (period a l p) (2*names a) true (chart a l p)

theorem helpers_count (a l : ℕ) (p : Source) : 2*(pegs (plans a l p)).length=helpers a l p := by
  have n := num_pegs (plans a l p)
  rw [plans,holes_rows,row_length (room ..)] at n
  dsimp only [helpers]
  rw [←n,Nat.add_sub_cancel]
  rfl

#print axioms helpers_count
end SafeFind.Raw
