import PhysicalPnp.ClausePairProbe

/-! A single-variable probe of a proper linear 3-CNF always has a binary
completion. Among clauses containing the fixed variable, no other variable
can occur in two clauses. All remaining literals of those clauses can
therefore be satisfied at once, for either choice of the fixed bit. -/
namespace PhysicalPnp.ClauseLinearProbe

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClausePairBlindRestriction (restrict row)
open ClausePairProbe (Feasible impossible refutes)

def names (c : CNF.Clause α) : List α := c.map Prod.fst

def OverlapOne (c d : CNF.Clause α) : Prop :=
  ∀ i∈names c,i∈names d → ∀ j∈names c,j∈names d → j=i

def Linear (F : CNF α) := F.Pairwise OverlapOne

def Proper (F : CNF α) := ∀ c∈F,(names c).Nodup ∧ c.length=3

theorem overlap_symmetric : Symmetric (@OverlapOne α) :=
  fun _ _ h i id ic j jd jc=>h i ic id j jc jd

private theorem name_of_literal {c : CNF.Clause α} {l : α×Bool} (hl : l∈c) : l.1∈names c :=
  List.mem_map_of_mem hl

/-- A public residual assignment. The pinned site keeps its specified value.
Every other site receives true whenever a touched original clause contains
its positive literal; all other sites receive false. -/
def completion (F : Formula n) (i : Fin n) (b : Bool) (j : Fin n) : Bool :=
  if j=i then b else F.any (fun c=>decide (i∈names c ∧ (j,true)∈c))

private theorem other_literal {c : CNF.Clause (Fin n)} (i : Fin n)
    (distinct : (names c).Nodup) (width : c.length=3) : ∃l∈c,l.1≠i := by
  obtain ⟨u,v,w,rfl⟩ := List.length_eq_three.mp width
  have uv : u.1≠v.1 := fun eq=>
    (List.nodup_cons.mp distinct).1 (by simp [names,eq])
  by_cases hu : u.1=i
  · exact ⟨v,by simp,fun hv=>uv (hu.trans hv.symm)⟩
  · exact ⟨u,by simp,hu⟩

/-- Every off-pivot literal in a touched source row receives its requested sign. -/
theorem satisfies_literal (F : Formula n) (proper : Proper F) (linear : Linear F)
    (i : Fin n) (b : Bool) (c : CNF.Clause (Fin n)) (mc : c∈F) (ic : i∈names c)
    (j : Fin n) (a : Bool) (literal : (j,a)∈c) (other : j≠i) : completion F i b j=a := by
  unfold completion
  rw [if_neg other]
  cases a with
  | true => exact List.any_eq_true.mpr ⟨c,mc,by simp [ic,literal]⟩
  | false =>
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨d,md,matchRow⟩ := List.any_eq_true.mp found
    obtain ⟨id,positive⟩ := of_decide_eq_true matchRow
    by_cases same : c=d
    · subst d
      have bad : (j,false)=(j,true) :=
        List.inj_on_of_nodup_map (proper c mc).1 literal positive rfl
      exact Bool.noConfusion (congrArg Prod.snd bad)
    · have overlap := List.Pairwise.forall overlap_symmetric linear mc md same
      exact other (overlap i ic id j (name_of_literal literal) (name_of_literal positive))

theorem feasible (F : Formula n) (proper : Proper F) (linear : Linear F) (i : Fin n) (b : Bool) :
    Feasible (restrict F i b) i b (completion F i b) := by
  refine ⟨by simp [completion],?_⟩
  intro r mr short
  obtain ⟨c,mc,kept⟩ := List.mem_filterMap.mp mr
  obtain ⟨distinct,width⟩ := proper c mc
  unfold row at kept
  split at kept
  · contradiction
  · obtain rfl := Option.some.inj kept
    have touches : i∈names c := by
      by_contra away
      have unchanged : (c.filter (fun l=>decide (l.1≠i)))=c :=
        List.filter_eq_self.mpr (fun l hl=>decide_eq_true (fun eq=>away (eq ▸ name_of_literal hl)))
      rw [unchanged,width] at short
      omega
    obtain ⟨⟨j,a⟩,literal,other⟩ := other_literal i distinct width
    apply List.any_eq_true.mpr
    exact ⟨(j,a),List.mem_filter.mpr ⟨literal,decide_eq_true other⟩,
      by simp [satisfies_literal F proper linear i b c mc touches j a literal other]⟩

theorem impossible_false (F : Formula n) (proper : Proper F) (linear : Linear F) (i : Fin n) (b : Bool) :
    impossible F i b=false := by
  apply Bool.eq_false_iff.mpr
  exact fun bad=>(ClausePairProbe.impossible_iff F i b).mp bad ⟨_,feasible F proper linear i b⟩

theorem refutes_false (F : Formula n) (proper : Proper F) (linear : Linear F) : refutes F=false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨i,blocked,_⟩ := (ClausePairProbe.refutes_iff F).mp bad
  rw [impossible_false F proper linear] at blocked
  contradiction

end PhysicalPnp.ClauseLinearProbe
