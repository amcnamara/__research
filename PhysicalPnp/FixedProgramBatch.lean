import PhysicalPnp.FixedProgramLogic

/-! Several output bits can share the same read-only data. A batch writes
each addressed result and preserves every site outside its destinations. -/
namespace PhysicalPnp.FixedProgram

open private all_update from PhysicalPnp.FixedProgramLogic

private theorem rows_update [DecidableEq I] (rows : List (List I)) (v : I→Bool) (dst : I) (bit : Bool)
    (fresh : ∀row∈rows,dst∉row) :
    rows.any (fun row=>row.all (Function.update v dst bit)) = rows.any (fun row=>row.all v) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have head := all_update dst row v bit (fresh row (by simp))
    rw [List.any_cons,List.any_cons,head,ih (fun t ht => fresh t (by simp [ht]))]

def batch (dst : J→I) (rows : J→List (List I)) (ids : List J) : List (Access I) :=
  ids.flatMap fun j => (Equation.mk (dst j) (rows j)).code

theorem batch_result [DecidableEq I] (dst : J ↪ I) (rows : J→List (List I)) (ids : List J)
    (fresh : ∀i j row,row∈rows i → dst j∉row) (b : Bank I) :
    let result := (evaluate (batch dst rows ids) b).mem
    (∀j∈ids,result (dst j)=(rows j).any (fun row=>row.all b.mem)) ∧
    ∀i,(∀j∈ids,i≠dst j) → result i=b.mem i := by
  induction ids generalizing b with
  | nil => exact ⟨by simp,fun _ _=>rfl⟩
  | cons u rest ih =>
    let bit := (rows u).any (fun row=>row.all b.mem)
    let b' : Bank I := ⟨bit,Function.update b.mem (dst u) bit⟩
    have step : evaluate (batch dst rows (u::rest)) b = evaluate (batch dst rows rest) b' := by
      change evaluate ((Equation.mk (dst u) (rows u)).code ++ _) b=_
      rw [evaluate_append,Equation.correct _ _ (fresh u u)]
      rfl
    dsimp only
    rw [step]
    obtain ⟨hits,away⟩ := ih b'
    constructor
    · intro j mem
      by_cases later : j∈rest
      · exact (hits j later).trans (rows_update (rows j) b.mem (dst u) bit (fresh j u))
      · have same : j=u := (List.mem_cons.mp mem).resolve_right later
        subst j
        have untouched : ∀j∈rest,dst u≠dst j := by
          intro j hj eq
          exact later (by rw [dst.injective eq]; exact hj)
        rw [away _ untouched]
        exact Function.update_self ..
    · intro i outside
      rw [away _ (fun j hj=>outside j (by simp [hj]))]
      exact Function.update_of_ne (outside u (by simp)) _ _

theorem batch_bound (dst : J→I) (rows : J→List (List I)) (ids : List J) (w h : ℕ)
    (wide : ∀j∈ids,∀row∈rows j,row.length≤w) (tall : ∀j∈ids,(rows j).length≤h) :
    (batch dst rows ids).length≤(2+(w+3)*h)*ids.length := by
  induction ids with
  | nil => simp [batch]
  | cons j ids ih =>
    have rest := ih (fun t ht=>wide t (by simp [ht])) (fun t ht=>tall t (by simp [ht]))
    have first := Equation.cost (⟨dst j,rows j⟩ : Equation I) w (wide j (by simp))
    have head := first.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (w+3) (tall j (by simp))) 2)
    change ((Equation.mk (dst j) (rows j)).code ++ batch dst rows ids).length≤_*(ids.length+1)
    rw [List.length_append,Nat.mul_succ]
    omega

end PhysicalPnp.FixedProgram
