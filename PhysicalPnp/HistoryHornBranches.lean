import PhysicalPnp.HistoryWriterHorn

/-! Splitting the exceptional clauses on a signed literal gives an explicit
list of Horn formulas over the very same names. Width four bounds the
number of leaves by four to the number of non-Horn clauses. -/
namespace PhysicalPnp.HistoryWriter.Horn

open Std.Sat

private def exceptional (c : CNF.Clause α) : Bool := 1 < (c.map Prod.snd).count true

def alternatives (c : CNF.Clause α) : List (CNF.Clause α) :=
  if exceptional c then c.map (fun lit => [lit]) else [c]

def branches : CNF α → List (CNF α)
  | [] => [[]]
  | c::F => (alternatives c).flatMap (fun row => (branches F).map (row :: ·))

private theorem choices (a : α → Bool) (c : CNF.Clause α) :
    (∃ row ∈ alternatives c, row.eval a = true) ↔ c.eval a = true := by
  by_cases h : exceptional c
  · simp only [alternatives,if_pos h,List.mem_map]
    constructor
    · rintro ⟨_,⟨lit,mem,rfl⟩,yes⟩
      exact List.any_eq_true.mpr ⟨lit,mem,by simpa only [CNF.Clause.eval_cons,CNF.Clause.eval_nil,Bool.or_false] using yes⟩
    · intro yes
      obtain ⟨lit,mem,hit⟩ := List.any_eq_true.mp yes
      exact ⟨[lit],⟨lit,mem,rfl⟩,by simpa only [CNF.Clause.eval_cons,CNF.Clause.eval_nil,Bool.or_false] using hit⟩
  · simp [alternatives,h]

private theorem member (c : CNF.Clause α) (F G : CNF α) :
    G ∈ branches (c::F) ↔ ∃ row ∈ alternatives c, ∃ tail ∈ branches F, G = row::tail := by
  simp [branches,eq_comm]

/-- Every individual assignment has the same disjunctive truth value in
the branch list as in the original file. -/
theorem branches_eval (a : α → Bool) (F : CNF α) :
    (∃ G ∈ branches F, G.eval a = true) ↔ F.eval a = true := by
  induction F with
  | nil => simp [branches,CNF.eval]
  | cons c F ih =>
    constructor
    · rintro ⟨G,h,good⟩
      obtain ⟨row,hr,tail,ht,rfl⟩ := (member c F G).mp h
      have both : row.eval a = true ∧ tail.eval a = true := by simpa [CNF.eval] using good
      exact Bool.and_eq_true_iff.mpr ⟨(choices a c).mp ⟨row,hr,both.1⟩,ih.mp ⟨tail,ht,both.2⟩⟩
    · intro good
      have both : c.eval a = true ∧ CNF.eval a F = true := by simpa [CNF.eval] using good
      obtain ⟨row,hr,yes⟩ := (choices a c).mpr both.1
      obtain ⟨tail,ht,ok⟩ := ih.mpr both.2
      exact ⟨row::tail,(member ..).mpr ⟨row,hr,tail,ht,rfl⟩,Bool.and_eq_true_iff.mpr ⟨yes,ok⟩⟩

private theorem chosen_horn (c row : CNF.Clause α) (h : row ∈ alternatives c) : exceptional row = false := by
  by_cases ex : exceptional c
  · obtain ⟨lit,_,rfl⟩ := List.mem_map.mp (by simpa only [alternatives,if_pos ex] using h)
    rcases lit with ⟨v,_|_⟩ <;> rfl
  · have eq : row = c := by simpa [alternatives,ex] using h
    simpa [eq] using Bool.eq_false_iff.mpr ex

theorem branches_horn (F G : CNF α) (h : G ∈ branches F) : exceptions G = 0 := by
  induction F generalizing G with
  | nil =>
    obtain rfl : G=[] := by simpa [branches] using h
    rfl
  | cons c F ih =>
    obtain ⟨row,hr,tail,ht,rfl⟩ := (member c F G).mp h
    have ok := chosen_horn c row hr
    change (row::tail).countP exceptional = 0
    simp [List.countP_cons,ok,show tail.countP exceptional = 0 from ih tail ht]

theorem branch_count (F : CNF α) (width : widthFour F) : (branches F).length ≤ 4^(exceptions F) := by
  induction F with
  | nil => exact Nat.le_refl 1
  | cons c F ih =>
    have tail := ih (fun q hq => width q (List.mem_cons_of_mem _ hq))
    have len : (branches (c::F)).length = (alternatives c).length*(branches F).length := by
      simp [branches,List.length_flatMap,List.map_map,Function.comp_def]
    rw [len]
    have cw := width c (by simp)
    change _ ≤ 4^((c::F).countP exceptional)
    by_cases h : exceptional c
    · simp only [alternatives,if_pos h,List.length_map,List.countP_cons,h,ite_true,pow_succ]
      exact (Nat.mul_le_mul cw tail).trans_eq (Nat.mul_comm ..)
    · simpa [alternatives,h,List.countP_cons] using tail

/-- A logarithmic exception count costs polynomially many Horn leaves.
The condition avoids rounding logarithms and covers empty formulas. -/
theorem polynomial_leaves (F : CNF α) (width : widthFour F) (k : ℕ)
    (logarithmic : 2^(exceptions F) ≤ (F.length+1)^k) :
    (branches F).length ≤ (F.length+1)^(2*k) := by
  calc
    _ ≤ 4^(exceptions F) := branch_count F width
    _ = (2^(exceptions F))^2 := by rw [←pow_mul,show 4=2^2 by decide,←pow_mul,Nat.mul_comm 2]
    _ ≤ ((F.length+1)^k)^2 := Nat.pow_le_pow_left logarithmic _
    _ = _ := by rw [←pow_mul,Nat.mul_comm k]

end PhysicalPnp.HistoryWriter.Horn
