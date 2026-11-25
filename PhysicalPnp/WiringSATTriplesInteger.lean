import PhysicalPnp.WiringSATTriplesRaw

/-! Every output has an explicit three-level integer solution to its row
sums. Give all original data the value false, and change each clause prefix
from zero to one at its first gate. Negative values may occur on the split
of that first literal. Boolean solutions still decide the original input. -/

namespace PhysicalPnp.WiringSATTriples

open LocalReferenceSpin (Formula Occ literal)
open SharingCircle (Triple)
open WiringResidue (Wiring)

def SumRows (ts : Wiring α) (v : α→ℤ) := ∀t∈ts,v t.a+v t.b+v t.c=1

private def rail (u : ℤ) (s : Bool) := if s then u else 1-u
private def accLevel (j : ℕ) : ℤ := if j=0 then 0 else 1
private def litLevel (pos : Bool) : ℤ := if pos then 0 else 1

private def split (j : ℕ) (pos : Bool) : Fin 3→ℤ :=
  ![1-accLevel j,litLevel pos-(1-accLevel j),1-litLevel pos]

def integerExtend (F : Formula n) : Site F → ℤ
  | .inl i => if i=0 then 1 else 0
  | .inr (.inl (_,s)) => rail 0 s
  | .inr (.inr (.inl (p,s))) => rail (accLevel p.2.val) s
  | .inr (.inr (.inr (g,i))) => split g.2.val (literal F g).2 i

theorem integer_extend_range (F : Formula n) (s : Site F) :
    -1 ≤ integerExtend F s ∧ integerExtend F s≤1 := by
  rcases s with i | (⟨i,b⟩ | (⟨p,b⟩ | ⟨g,i⟩))
  · by_cases h : i=0 <;> simp [integerExtend,h]
  · cases b <;> simp [integerExtend,rail]
  · cases b <;> by_cases h : p.2.val=0 <;> simp [integerExtend,rail,accLevel,h]
  · fin_cases i <;> cases b : (literal F g).2 <;> by_cases h : g.2.val=0 <;>
      simp [integerExtend,split,accLevel,litLevel,h,b]

theorem integer_extend_rows (F : Formula n) (noEmpty : []∉F) : SumRows (compile F) (integerExtend F) := by
  have final_ (c : Fin F.length) : F[c].length≠0 := by
    intro h
    exact noEmpty (List.length_eq_zero_iff.mp h ▸ List.getElem_mem c.isLt)
  simp only [SumRows,compile,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    List.mem_finRange,stage_mem,occurrence_mem,true_implies]
  constructor
  · constructor
    · constructor
      · constructor
        · simp [anchors,fixed,integerExtend]
        · intro i; rfl
      · intro p
        change accLevel p.2.val+(1-accLevel p.2.val)+0=1
        omega
    · intro c
      have last_ : F[c.val]≠[] := by
        intro h; exact final_ c (List.length_eq_zero_iff.mpr h)
      simp [pins,stage,fixed,integerExtend,rail,accLevel,last_]
  · rintro ⟨c,j⟩
    have cast_ : j.castSucc=0 ↔ j.val=0 := ⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
    cases b : (literal F ⟨c,j⟩).2 <;> by_cases h : j.val=0 <;>
      simp [gate,before,after_,aux,data,stage,integerExtend,split,accLevel,litLevel,rail,
        cast_,h,b]

private def assign (e : α≃Fin d) (v : α→ℤ) (i : ℕ) : ℤ :=
  if h : i<d then v (e.symm ⟨i,h⟩) else 0

private theorem assign_at (e : α≃Fin d) (v : α→ℤ) (s : α) :
    assign e v (e s).val=v s := by simp [assign,(e s).isLt]

private theorem assign_range (e : α≃Fin d) (v : α→ℤ) (bounds : ∀s,-1 ≤ v s ∧ v s≤1) (i : ℕ) :
    -1 ≤ assign e v i ∧ assign e v i≤1 := by
  by_cases h : i<d
  · simpa only [assign,dif_pos h] using bounds (e.symm ⟨i,h⟩)
  · simp [assign,h]

/-- Outside the dense printed range, use zero. Inside, the public directory
recovers the tag without solving any of the Boolean constraints. -/
def integerSetting (w : Word) : ℕ→ℤ :=
  let F := (source w).formula
  assign (numbering F) (integerExtend F)

theorem integer_range (w : Word) (i : ℕ) :
    -1 ≤ integerSetting w i ∧ integerSetting w i≤1 :=
  assign_range _ _ (integer_extend_range _) i

private theorem stored (w : Word) (s : Site (source w).formula) :
    integerSetting w ((numbering (source w).formula) s).val=integerExtend (source w).formula s :=
  assign_at _ _ s

theorem integer_rows (w : Word) : SumRows (board w) (integerSetting w) := by
  intro t ht
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp ht
  let f := numbering (source w).formula
  change integerSetting w (f u.a).val+integerSetting w (f u.b).val+integerSetting w (f u.c).val=1
  rw [stored,stored,stored]
  exact integer_extend_rows _ (nonempty_rows w) u mem

end PhysicalPnp.WiringSATTriples
