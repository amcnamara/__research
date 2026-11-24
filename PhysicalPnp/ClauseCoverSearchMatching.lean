import PhysicalPnp.ClauseCoverSearchFamily

/-! Pairwise disjoint clauses with at least three occurrences require
independent deletions. On the 35-site files this lower bound is exactly
three. For a family of disjoint positive triples it grows with every added
clause, although setting every variable true satisfies the entire family. -/
namespace PhysicalPnp.ClauseCoverSearchFamily

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseCoverSearch (Covers)
open ClauseLocalBlocks (scope)

private theorem hits {s : Finset (Fin n)} {F : Formula n} (cover : Covers s F) (c : CNF.Clause (Fin n))
    (mem : c∈F) (long : 2<c.length) : ∃ l∈c,l.1∈s := by
  by_contra! misses
  have kept : c.filter (fun l=>decide (l.1∉s))=c := List.filter_eq_self.mpr (fun l hl=>by simp [misses l hl])
  have small := cover c mem
  rw [kept] at small
  omega

/-- This lower bound counts distinct variable names even if a clause repeats
a literal. All clauses in the selected family must have disjoint name sets. -/
theorem matching_lower {F : Formula n} (rows : Fin b→CNF.Clause (Fin n)) (present : ∀i,rows i∈F)
    (long : ∀i,2<(rows i).length) (separate : ∀i j,i≠j → Disjoint (scope (rows i)) (scope (rows j)))
    (s : Finset (Fin n)) (cover : Covers s F) : b≤s.card := by
  classical
  choose lit inside selected using fun i=>hits cover (rows i) (present i) (long i)
  have named (i) : (lit i).1∈scope (rows i) := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,inside i,rfl⟩)
  have inj : Function.Injective (fun i=>(lit i).1) := by
    intro i j eq
    by_contra diff
    change (lit i).1=(lit j).1 at eq
    exact Finset.disjoint_left.mp (separate i j diff) (named i) (eq.symm ▸ named j)
  simpa using (Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=s) (fun i=>(lit i).1)
    (fun i _=>selected i) inj.injOn)

private def selectedCube (yes : Bool) (i : Fin 3) : CNF.Clause (Fin 35) :=
  ClauseLinearCover.mount (ClauseLinearWord.cubeSource yes) (i.castLE (by decide)) (![0,1,4] i)

private theorem cube_selection : ∀yes,
    (∀i,selectedCube yes i∈ClauseLinearWord.cube yes) ∧ (∀i,2<(selectedCube yes i).length) ∧
    ∀i j,i≠j → Disjoint (scope (selectedCube yes i)) (scope (selectedCube yes j)) := by decide +kernel

/-- Three disjoint rows witness optimality of the numerical cover bound on
both members of the matched control. -/
theorem matched_minimum (yes : Bool) :
    (∃s : Finset (Fin 35),s.card=3 ∧ Covers s (ClauseLinearWord.cube yes)) ∧
    ∀s,Covers s (ClauseLinearWord.cube yes) → 3≤s.card := by
  obtain ⟨mem,long,separate⟩ := cube_selection yes
  exact ⟨⟨_,data_count 3 8,linear_cover (ClauseLinearWord.cubeSource yes)⟩,
    matching_lower (selectedCube yes) mem long separate⟩

/-- Inspect the actual numeric assignment returned for a matched input. Its
three source bits give the unique legal word, and the result carries a strict
improvement on the corresponding two-track signed board. -/
theorem matched_witness (yes : Bool) (r : SpectralRawSearch.Result)
    (hit : ClauseCoverSearch.search 3 (ClauseLinearWord.cubeFile yes)=some r) :
    yes=true ∧ (fun i=>r.raw (ClauseLinearCover.data 8 i).val)=ClauseOverlapCube.row 2 ∧
    IsingImprovement.weight r.input.formula (EqualityChainCut.candidate r.input.formula r.assignment)= -2 := by
  obtain ⟨⟨F,parsed,sat⟩,cut⟩ := ClauseCoverSearch.certificate _ _ r hit
  obtain rfl := Option.some.inj (parsed.symm.trans (HistoryCNF.parse_serialize (ClauseLinearWord.cube yes)))
  have publicModel := (CNF.eval_relabel Fin.val r.raw (ClauseLinearWord.cube yes)).symm.trans sat
  have sourceModel := ClauseLinearCover.project_accepts (ClauseLinearWord.cubeSource yes) _ publicModel
  rw [ClauseLinearWord.source_cube] at sourceModel
  obtain ⟨side,unique⟩ := (ClauseOverlapCube.unique ..).mp sourceModel
  exact ⟨side,unique,cut⟩

def tripleSite (i : Fin b) (j : Fin 3) : Fin (b*3) := finProdFinEquiv (i,j)

def positiveTriple (i : Fin b) : CNF.Clause (Fin (b*3)) :=
  [(tripleSite i 0,true),(tripleSite i 1,true),(tripleSite i 2,true)]

def disjointTriples (b : ℕ) : Formula (b*3) := List.ofFn positiveTriple

theorem disjoint_satisfied (b : ℕ) : (disjointTriples b).eval (fun _=>true)=true := by
  simp [disjointTriples,positiveTriple,CNF.eval,CNF.Clause.eval,List.all_eq_true]

private theorem in_triple (i : Fin b) (v : Fin (b*3)) (h : v∈scope (positiveTriple i)) :
    ∃j,tripleSite i j=v := by
  simp only [scope,positiveTriple,List.map_cons,List.map_nil,List.mem_toFinset,List.mem_cons,List.not_mem_nil,
    or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem disjoint_minimum (b : ℕ) :
    (∃s : Finset (Fin (b*3)),s.card=b ∧ Covers s (disjointTriples b)) ∧
    ∀s,Covers s (disjointTriples b) → b≤s.card := by
  let first (i : Fin b) := tripleSite i 0
  let s := Finset.univ.image first
  have inj : Function.Injective first := fun _ _ h=>congrArg Prod.fst (finProdFinEquiv.injective h)
  refine ⟨⟨s,by simp [s,Finset.card_image_of_injective _ inj],?_⟩,?_⟩
  · intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    have hit : tripleSite i 0∈s := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    change (([(tripleSite i 0,true),(tripleSite i 1,true),(tripleSite i 2,true)] : CNF.Clause _).filter _).length≤2
    rw [List.filter_cons_of_neg (by simpa using hit)]
    exact List.length_filter_le _ _
  · apply matching_lower (positiveTriple (b:=b)) (fun i=>List.mem_ofFn.mpr ⟨i,rfl⟩) (fun _=>by simp [positiveTriple])
    intro i j diff
    apply Finset.disjoint_left.mpr
    intro site left right
    obtain ⟨a,rfl⟩ := in_triple i site left
    obtain ⟨c,eq⟩ := in_triple j _ right
    exact diff (congrArg Prod.fst (finProdFinEquiv.injective eq.symm))

end PhysicalPnp.ClauseCoverSearchFamily
