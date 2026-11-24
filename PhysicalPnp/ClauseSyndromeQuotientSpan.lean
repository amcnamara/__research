import PhysicalPnp.ClauseSyndromeQuotient

/-! A batch of freely selectable binary sites can be eliminated once for all
subsequent targets. Two physical readings have the same representative exactly
when their symmetric difference belongs to the span of the original sites. -/
namespace PhysicalPnp.ClauseSyndrome.Quotient.Batch

open scoped symmDiff

def pivots : (xs : List (Signal r))→List (Signal r)
  | []=>[]
  | a::xs=>a::pivots (xs.map (project a))
termination_by xs=>xs.length

def run : List (Signal r)→Signal r→Signal r
  | [],s=>s
  | a::ys,s=>run ys (project a s)

def modulo (xs : List (Signal r)) (s : Signal r) := run (pivots xs) s

theorem run_zero (ps : List (Signal r)) : run ps ∅=∅ := by
  induction ps with | nil=>rfl | cons a ps ih=>simp [run,ih]

theorem run_add (ps : List (Signal r)) (u v : Signal r) : run ps (u ∆ v)=run ps u ∆ run ps v := by
  induction ps generalizing u v with
  | nil=>rfl
  | cons a ps ih=>simp [run,project_add,ih]

theorem test_step (a : Signal r) (xs : List (Signal r)) (s : Signal r) :
    project a s∈span (xs.map (project a)) ↔ s∈span (a::xs) := by
  rw [map_span _ (project_zero _) (project_add _),Finset.mem_image,mem_span_cons]
  constructor
  · rintro ⟨v,h,eq⟩
    rcases (project_eq ..).mp eq with rfl|rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (yes|yes)
    · exact ⟨s,yes,rfl⟩
    · exact ⟨a ∆ s,yes,(project_eq ..).mpr (Or.inr rfl)⟩

theorem vanishes (xs : List (Signal r)) (s : Signal r) : modulo xs s=∅ ↔ s∈span xs := by
  fun_induction pivots xs generalizing s with
  | case1=>simp [modulo,pivots,run,span]
  | case2 a xs ih=>
    have rec_ : modulo (xs.map (project a)) (project a s)=∅ ↔
        project a s∈span (xs.map (project a)) := by simpa using ih (project a s)
    exact (by simpa only [modulo,pivots,run] using rec_.trans (test_step a xs s))

theorem cosets (xs : List (Signal r)) (u v : Signal r) :
    modulo xs u=modulo xs v ↔ u ∆ v∈span xs := by
  rw [←vanishes]
  simp only [modulo,run_add,Finset.symmDiff_eq_empty]

def binaryCells (xs : List (Signal r)) : List (Cell r) := xs.map fun a=>⟨a,∅⟩

private theorem binary_outputs (xs : List (Signal r)) : outputs (binaryCells xs)=span xs := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    change (outputs (binaryCells xs) ∪ (outputs (binaryCells xs)).image (fun s=>a ∆ s)) ∪
      (outputs (binaryCells xs)).image (fun s=>(∅ : Signal r) ∆ s)=_
    rw [ih]
    simp [span,Finset.union_left_comm,Finset.union_assoc,Finset.union_comm]

theorem all_at_once (xs : List (Signal r)) (cs : List (Cell r)) (t : Signal r) :
    modulo xs t∈outputs (cs.map (Tile.liftCell (modulo xs))) ↔ t∈outputs (binaryCells xs++cs) := by
  have z : modulo xs ∅=∅ := run_zero _
  have add (u v : Signal r) : modulo xs (u ∆ v)=modulo xs u ∆ modulo xs v := run_add ..
  rw [Tile.lifted_outputs (modulo xs) z add,Finset.mem_image,outputs_split,binary_outputs]
  constructor
  · rintro ⟨s,legal,same⟩
    exact ⟨s ∆ t,(cosets ..).mp same,by simpa using legal⟩
  · rintro ⟨delta,available,legal⟩
    exact ⟨delta ∆ t,legal,(cosets ..).mpr (by simpa using available)⟩

end PhysicalPnp.ClauseSyndrome.Quotient.Batch
