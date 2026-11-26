import PhysicalPnp.BalancedCoverSource

/-! Every signed CNF with at least two literals per clause has an explicit
nonnegative doubled cover with correct source anchors and equal weights on
both polarities. Duplicating each occurrence ensures this arity condition
without changing any Boolean assignment's verdict. -/
namespace PhysicalPnp.BalancedCoverSource.Half
open LocalReferenceSpin (Formula)
open WiringSATTriples

def level (j : ℕ) : ℤ := min j 2
def gain (j : ℕ) : ℤ := if j<2 then 1 else 0
def wires (F : Formula n) : Site F→ℤ
  | .inl i => if i=0 then 2 else 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl (p,s))) => if s then level p.2.val else 2-level p.2.val
  | .inr (.inr (.inr (g,i))) =>
    if i=0 then gain g.2.val else if i=1 then 1-gain g.2.val else level g.2.val-(1-gain g.2.val)

theorem corrected (F : Formula n) (i : Fin 4) : wires F (fixed F i)=if i=0 then 2 else 0 := rfl
theorem data_half (F : Formula n) (i : Fin n) (s : Bool) : wires F (data F i s)=1 := rfl

private theorem level_succ (j : ℕ) : level (j+1)=level j+gain j := by
  unfold level gain
  split <;> omega

theorem bounds (F : Formula n) (s : Site F) : 0≤wires F s ∧ wires F s≤2 := by
  rcases s with i|(⟨v,b⟩|(⟨p,b⟩|⟨g,i⟩))
  · simp only [wires];split <;> norm_num
  · norm_num [wires]
  · cases b <;> simp [wires,level]
  · fin_cases i <;> by_cases h:g.2.val<2 <;> simp [wires,gain,level,h]
    omega

theorem rows (F : Formula n) (size : ∀c∈F,2≤c.length) : Rows (compile F) (wires F) := by
  simp only [Rows,compile,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    List.mem_finRange,stage_mem,occurrence_mem,true_implies]
  constructor
  · constructor
    · constructor
      · constructor
        · simp [anchors,fixed,wires]
        · intro i;rfl
      · intro p;simp [stagePair,stage,fixed,wires]
    · intro c
      have h : 2≤F[c.val].length := size _ (List.getElem_mem c.isLt)
      simp [pins,stage,fixed,wires,level,Nat.min_eq_right h]
      exact h
  · rintro ⟨c,j⟩
    simp [gate,before,after_,aux,data,stage,wires,level_succ]
    omega

def twice (F : Formula n) : Formula n := F.map (fun c=>c++c)

theorem same_eval (F : Formula n) (x : Fin n→Bool) : (twice F).eval x=F.eval x := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have first : (c++c).eval x=c.eval x := by simp [Std.Sat.CNF.Clause.eval]
    change ((c++c).eval x && (twice F).eval x)=(c.eval x && Std.Sat.CNF.eval x F)
    rw [first,ih]

theorem twice_rows (F : Formula n) (nonempty_ : []∉F) : Rows (compile (twice F)) (wires (twice F)) := by
  apply rows
  intro c h
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp h
  have positive : 0<d.length := List.length_pos_iff.mpr (fun empty=>nonempty_ (empty ▸ mem))
  rw [List.length_append]
  omega

theorem source_decision (w : Word) : (∃ x,Checks (compile (twice (source w).formula)) x) ↔ HistoryCNF.BinarySAT w := by
  rw [feasible]
  simp only [same_eval,source_iff]

theorem source_setting (w : Word) : Rows (compile (twice (source w).formula)) (wires (twice (source w).formula)) :=
  twice_rows _ (nonempty_rows w)

end PhysicalPnp.BalancedCoverSource.Half
