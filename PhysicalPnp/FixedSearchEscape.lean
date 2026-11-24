import PhysicalPnp.FixedSearchDelay
import PhysicalPnp.FixedSearchLast

/-! The linear-delay family is caught by one particular ordinary tape
program in the original catalog. Its polynomial and code index are shared
by all choices of padding, dimension and target assignment. -/
namespace PhysicalPnp.FixedSearch.Padded

open Std.Sat
open private eval_grows from PhysicalPnp.BackgroundAdvice

private noncomputable def ask (u : ℕ) := Program.answer (Program.source Last.machine) u

private theorem guesses (u : ℕ) (ids : List (Fin d)) (v : Fin d → Bool) (pre : CNF (Fin d))
    (is : List (Fin d)) (covered : ∀ j∈is, j∈ids)
    (ready : ∀ q∈(choose (ask u) (pre++ids.map (fun j=>[(j,v j)])) is).queries,
      Last.clock.eval q.length ≤ u) :
    (choose (ask u) (pre++ids.map (fun j=>[(j,v j)])) is).bits = is.map v := by
  induction is generalizing pre with
  | nil => rfl
  | cons i is ih =>
    let tail := ids.map (fun j=>[(j,v j)])
    let q := HistoryCNF.serialize (pin (pre++tail) i false)
    have known := Last.predicts_tail i pre ids v (covered i (by simp))
    have timely : Last.clock.eval q.length ≤ u := ready q (by simp [q,tail,choose])
    change (Last.machine.run (Last.machine.initial q []) (Last.clock.eval q.length)).control = .halt (!v i) at known
    have exactAnswer : ask u q = !v i := by
      unfold ask Program.answer
      rw [Program.native,Last.machine.halt_persists _ timely known]
      cases v i <;> rfl
    have rest := ih (pin pre i (!(ask u q))) (fun j hj => covered j (by simp [hj]))
      (fun y used => ready y (List.mem_cons_of_mem _ used))
    change (!(ask u q)) :: (choose (ask u) (pin pre i (!(ask u q))++tail) is).bits = v i :: is.map v
    rw [rest,exactAnswer,Bool.not_not]

private def value (v : Fin d → Bool) (i : Fin (List.range d).length) := v ⟨i.val,by simpa using i.isLt⟩

@[simp] private theorem value_coord (v : Fin d → Bool) (i : Fin d) : value v (coordinate i)=v i := rfl

private def ids (d : ℕ) := (List.finRange d).map coordinate

private theorem inside (i : Fin (List.range d).length) : i ∈ ids d := by
  let j : Fin d := ⟨i.val,by simpa using i.isLt⟩
  exact List.mem_map.mpr ⟨j,List.mem_finRange _,Fin.ext rfl⟩

private theorem packed_form (pre : CNF (Fin d)) (v : Fin d → Bool) :
    dense (pre++units v) = dense pre ++ (ids d).map (fun j=>[(j,value v j)]) := by
  simp [dense,ids,units,CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def]

/-- Any prefix on these variables is allowed. The final units cover every
coordinate, and their assignment must satisfy the complete formula. -/
theorem units_hit (pre : CNF (Fin d)) (v : Fin d → Bool)
    (valid : (pre++units v).eval v=true) (u : ℕ)
    (late : (deadline Last.machine Last.clock).eval (HistoryCNF.serialize (pre++units v)).length ≤ u) :
    (search u (HistoryCNF.serialize (pre++units v))).isSome = true := by
  let x := HistoryCNF.serialize (pre++units v)
  let m := (List.range d).length
  let F := dense (pre++units v)
  have parseOK := parsed_units pre v
  have enough := input_bound x _ parseOK
  rw [deadline_eval] at late
  have ready (q : Word) (issued : q ∈ (choose (ask u) F (List.finRange m)).queries) :
      Last.clock.eval q.length ≤ u := by
    have short := query_bound (ask u) F (List.finRange m) q issued
    have cap : q.length ≤ querySize x.length := short.trans (by simpa [m,F] using enough)
    exact (eval_grows Last.clock cap).trans ((Nat.le_add_left _ (index Last.machine)).trans late)
  have path : (choose (ask u) F (List.finRange m)).bits = List.ofFn (value v) := by
    dsimp only [F] at ready ⊢
    rw [packed_form] at ready ⊢
    rw [List.ofFn_eq_map]
    exact guesses u (ids d) (value v) (dense pre) (List.finRange m) (fun j _=>inside j) ready
  have good : F.eval (value v) = true := by
    change (CNF.relabel coordinate (pre++units v)).eval (value v) = true
    simpa only [CNF.eval_relabel] using valid
  apply (search_hits u x).mpr
  refine ⟨u,le_rfl,(stage_hits u x).mpr ⟨index Last.machine,by omega,?_⟩⟩
  rw [catalog_index,trial,parseOK]
  change (if F.eval (assignment (choose (ask u) F (List.finRange m)).bits) then
    some (choose (ask u) F (List.finRange m)).bits else none).isSome = true
  simp only [path,assignment_full,good,if_true,Option.isSome_some]

theorem polynomial_hit (t : ℕ) (a : Fin d) (v : Fin d → Bool) (u : ℕ)
    (late : (deadline Last.machine Last.clock).eval (file t a v).length ≤ u) :
    (search u (file t a v)).isSome = true :=
  units_hit (pad t a) v ((forced t a v v).mpr rfl) u late

/-- A single polynomial catches every member of this family, without any
assumption on P versus NP. -/
theorem family_ceiling : ∃ p : Polynomial ℕ, ∀ (d t : ℕ) (a : Fin d) (v : Fin d → Bool),
    (search (p.eval (file t a v).length) (file t a v)).isSome = true :=
  ⟨deadline Last.machine Last.clock,fun _ t a v => polynomial_hit t a v _ le_rfl⟩

end PhysicalPnp.FixedSearch.Padded
