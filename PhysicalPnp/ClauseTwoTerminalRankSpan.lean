import PhysicalPnp.ClauseTwoTerminalRankDictionary
import PhysicalPnp.ClauseSyndromeFiberWork

/-! Unsubdivide each variable rail while retaining all private splice edges.
The represented parity span is unchanged. The resulting list of splice and
stage edges is independent by the fresh junction of each splice and the
injective boundary map on stage edges. This computes the exact binary rank. -/
namespace PhysicalPnp.ClauseTwoTerminal.Rank

open ClauseSyndrome (Cell Signal columns span span_add generator mem_span_cons gauss_iff)
open ClauseSyndrome.Independent (basis Free free_map)
open ClauseSyndrome
open Groups (splits)
open scoped symmDiff
open private changed_lane from PhysicalPnp.ClauseTwoTerminalTally
open private older from PhysicalPnp.ClauseTwoTerminalGroups
open private free_atoms absent from PhysicalPnp.ClauseSyndromeIndependentTransport

def stages (W : Wiring v c q) (ks : List (Fin q)) :=
  (List.finRange v).map (variableStage c) ++ (mentioned W ks).map (clauseStage v)

def normal (W : Wiring v c q) (ks : List (Fin q)) :=
  splits W ks ++ (stages W ks).map (stageEdge q)

theorem mem_normal (W : Wiring v c q) (ks : List (Fin q)) (s : Signal (Size v c q)) :
    s∈normal W ks ↔ s∈splits W ks ∨ (∃i,stageEdge q (variableStage c i)=s) ∨ s∈clauseRows W ks := by
  simp [normal,stages,List.map_append,List.map_map,clauseRows,Function.comp_def]

theorem subdivision (W : Wiring v c q) (ks : List (Fin q)) (i : Fin v) (b : Bool) :
    atRoot W ks i b ∆ stageEdge q (variableStage c i)∈span (splits W ks) := by
  induction ks with
  | nil=>simp [atRoot,tip,stageEdge,splits]
  | cons k ks ih=>
    rw [changed_lane,splits,mem_span_cons]
    split
    · exact Or.inr (by simpa only [symmDiff_assoc,symmDiff_symmDiff_cancel_left] using ih)
    · exact Or.inl (by simpa)

theorem span_normal (W : Wiring v c q) (ks : List (Fin q)) :
    span (basis (cells W ks))=span (normal W ks) := by
  rw [Transversal.dictionary_span]
  have toNormal : span (splits W ks)⊆span (normal W ks) :=
    Transversal.span_le fun s h=>generator _ s ((mem_normal ..).mpr (Or.inl h))
  have toColumns : span (splits W ks)⊆span (columns (cells W ks)) :=
    Transversal.span_le fun s h=>generator _ s ((mem_columns ..).mpr (Or.inr (Or.inl h)))
  apply Finset.Subset.antisymm <;> apply Transversal.span_le <;> intro s h
  · rcases (mem_columns ..).mp h with ⟨i,b,rfl⟩|sp|cl
    · have diff:=toNormal (subdivision W ks i b)
      have basic:=generator _ _ ((mem_normal W ks _).mpr (Or.inr (Or.inl ⟨i,rfl⟩)))
      simpa only [symmDiff_symmDiff_cancel_right] using span_add _ _ _ diff basic
    · exact generator _ _ ((mem_normal ..).mpr (Or.inl sp))
    · exact generator _ _ ((mem_normal ..).mpr (Or.inr (Or.inr cl)))
  · rcases (mem_normal ..).mp h with sp|⟨i,rfl⟩|cl
    · exact toColumns (generator _ _ sp)
    · have diff:=toColumns (subdivision W ks i true)
      have root:=generator _ _ ((mem_columns W ks _).mpr (Or.inl ⟨i,true,rfl⟩))
      simpa only [symmDiff_symmDiff_cancel_left] using span_add _ _ _ root diff
    · exact generator _ _ ((mem_columns ..).mpr (Or.inr (Or.inr cl)))

private theorem stages_nodup (W : Wiring v c q) (ks : List (Fin q)) : (stages W ks).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(List.nodup_finRange v).map (fun _ _ e=>var_eq.mp e),
    (List.nodup_dedup _).map (fun _ _ e=>clause_eq.mp e),?_⟩
  intro s l h
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp l
  obtain ⟨j,_,e⟩:=List.mem_map.mp h
  exact (var_ne_clause i j) e.symm

private theorem stage_free (q : ℕ) (ss : List (Fin s)) (nd : ss.Nodup) :
    Free (ss.map (stageEdge q)) := by
  let atoms:=ss.map fun i=>({i}:Signal s)
  have norm : ss.map (stageEdge q)=atoms.map (code q) := by simp [atoms,List.map_map,Function.comp_def]
  rw [norm,free_map _ code_empty (code_add q) code_injective]
  apply free_atoms _ (nd.map (fun _ _ e=>Finset.singleton_injective e))
  intro x h
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
  exact ⟨_,rfl⟩

private theorem splice_free (W : Wiring v c q) (ks : List (Fin q)) (nd : ks.Nodup)
    (ss : List (Fin (v+c))) (unique : ss.Nodup) : Free (splits W ks ++ ss.map (stageEdge q)) := by
  induction ks with
  | nil=>exact stage_free q ss unique
  | cons k ks ih=>
    obtain ⟨fresh,no⟩:=List.nodup_cons.mp nd
    refine ⟨?_,ih no⟩
    intro mem
    apply absent (joint (v+c) k) (splits W ks ++ ss.map (stageEdge q)) _ _ mem (split_contains W k ks fresh)
    intro u pu
    rcases List.mem_append.mp pu with old|stage
    · exact older W ks k fresh u old
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp stage
      rw [←code_one]
      exact joint_outside k _

theorem normal_free (W : Wiring v c q) (ks : List (Fin q)) (nd : ks.Nodup) : Free (normal W ks) :=
  splice_free W ks nd _ (stages_nodup W ks)

private theorem free_rank (xs : List (Signal r)) (free : Free xs) : Fiber.rank xs=xs.length := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have not_ : ClauseSyndrome.gauss xs a=false := Bool.eq_false_iff.mpr (fun z=>free.1 ((gauss_iff ..).mp z))
    simp [Fiber.rank,not_,ih free.2]

theorem rank (W : Wiring v c q) (ks : List (Fin q)) (nd : ks.Nodup) :
    Fiber.rank (basis (cells W ks))=v+ks.length+(mentioned W ks).length := by
  have card:=congrArg Finset.card (span_normal W ks)
  rw [Fiber.span_size,Fiber.span_size] at card
  have eq:=(pow_right_strictMono₀ (by decide : 1<(2:ℕ))).injective card
  rw [free_rank _ (normal_free W ks nd)] at eq
  simp only [normal,stages,List.length_append,splits_length,List.length_map,List.length_finRange] at eq
  omega

theorem excess (W : Wiring v c q) (ks : List (Fin q)) (nd : ks.Nodup) :
    Fiber.excess (basis (cells W ks))=(active W ks).length := by
  have combined:=Fiber.rank_excess (basis (cells W ks))
  rw [label_count W ks nd,rank W ks nd] at combined
  omega

end PhysicalPnp.ClauseTwoTerminal.Rank
