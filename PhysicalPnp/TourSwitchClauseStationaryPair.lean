import PhysicalPnp.TourSwitchClauseStationaryRank

/-! A growing SAT/UNSAT control for the uniform mean nullity. Every
variable appears in two unit clauses. Their signs determine satisfiability
while the site budget and uniform mean stationary dimension agree. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Std.Sat

def unitBank (n : ℕ) (second : Bool) : CNF (Fin n) :=
  (List.finRange n).flatMap (fun i=>[[(i,true)],[(i,second)]])

theorem bank_rows (n : ℕ) (second : Bool) : (unitBank n second).length=2*n := by
  have total (is : List (Fin n)) :
      (is.flatMap (fun i=>[[(i,true)],[(i,second)]])).length=2*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [ih]; omega
  simpa [unitBank] using total (List.finRange n)

private theorem bank_widths {is : List (Fin n)} (a b : Bool) :
    ((is.flatMap fun i=>[[(i,true)],[(i,a)]]).map List.length)=
      ((is.flatMap fun i=>[[(i,true)],[(i,b)]]).map List.length) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [ih]

theorem bank_slots (n : ℕ) (a b : Bool) : slots (unitBank n a)=slots (unitBank n b) := by
  unfold slots width unitBank
  rw [bank_widths a b]

theorem bank_sat (n : ℕ) (second : Bool) : (∃a,(unitBank (n+1) second).eval a=true) ↔ second=true := by
  constructor
  · rintro ⟨a,ok⟩
    have all_ := List.all_eq_true.mp ok
    have mem (v : Bool) (h : v=true ∨ v=second) : [(0,v)]∈unitBank (n+1) second := by
      rcases h with rfl|rfl <;> exact List.mem_flatMap.mpr ⟨0,List.mem_finRange _,by simp⟩
    have yes := all_ _ (mem true (Or.inl rfl))
    have other := all_ _ (mem second (Or.inr rfl))
    simp [CNF.Clause.eval] at yes other
    exact other.symm.trans yes
  · rintro rfl
    refine ⟨fun _=>true,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨i,_,rows⟩:=List.mem_flatMap.mp hc
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at rows
    subst c
    simp [CNF.Clause.eval]

private theorem uniform_clause (i : Fin n) (bit : Bool) :
    ClauseProductMean.clause [(i,bit)] (fun _=>1/2)=(1:ℚ)/2 := by
  rw [ClauseProductMean.unit]
  cases bit <;> norm_num [ClauseProductMean.bitMass]

theorem bank_mean (n : ℕ) (second : Bool) : ClauseProductMean.mean (unitBank n second) (fun _=>1/2)=n := by
  have total (is : List (Fin n)) :
      ClauseProductMean.mean (is.flatMap (fun i=>[[(i,true)],[(i,second)]])) (fun _=>1/2)=(is.length:ℚ) := by
    induction is with
    | nil => simp [ClauseProductMean.mean]
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,ClauseProductMean.mean,
        List.map_cons,List.sum_cons,uniform_clause,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
      linarith
  simpa [unitBank] using total (List.finRange n)

theorem bank_mean_rank (n : ℕ) (second : Bool) (K : Type*) [Field K] :
    let F:=unitBank n second
    (∑a,ClauseProductMean.mass (fun _=>1/2) a*
      (Module.finrank K (stationarySpace (program (slots F) F a) K):ℚ)) =
        1+(slots (unitBank n true):ℚ)*n := by
  dsimp only
  rw [rank_mean,bank_mean,bank_slots n second true]

end PhysicalPnp.TourSwitchClauseRouter
