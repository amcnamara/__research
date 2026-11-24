import PhysicalPnp.ClauseTwoTerminalRankFormula

/-! The public two-terminal target has a binary-label fiber exactly when
every clause has an occurrence. If it does, the Gaussian enumeration
materializes one candidate per assignment to the occurring variable names,
including on unsatisfiable inputs. Legal switch selections impose the
additional per-contact constraints checked by `panel_iff`. -/
namespace PhysicalPnp.ClauseTwoTerminal.Rank

open ClauseSyndrome
open ClauseSyndrome.Independent (basis)
open LocalReferenceSpin (Formula)
open Groups (splits)
open scoped symmDiff
open private older from PhysicalPnp.ClauseTwoTerminalGroups
open private absent from PhysicalPnp.ClauseSyndromeIndependentTransport

private theorem strip (W : Wiring v c q) (ks : List (Fin q)) (nd : ks.Nodup)
    (ss : List (Fin (v+c))) (t : Signal (v+c)) :
    code q t∈span (splits W ks ++ ss.map (stageEdge q)) ↔ code q t∈span (ss.map (stageEdge q)) := by
  induction ks with
  | nil=>rfl
  | cons k ks ih=>
    obtain ⟨fresh,unique⟩:=List.nodup_cons.mp nd
    change code q t∈span (splitEdge W k ks::(splits W ks++ss.map (stageEdge q))) ↔ _
    rw [mem_span_cons]
    constructor
    · rintro (old|hit)
      · exact (ih unique).mp old
      · exfalso
        refine absent (joint (v+c) k) _ ?_ _ hit ?_
        · intro u pu
          rcases List.mem_append.mp pu with old|stage
          · exact older W ks k fresh u old
          · obtain ⟨j,_,rfl⟩:=List.mem_map.mp stage
            rw [←code_one]
            exact joint_outside k _
        · exact Finset.mem_symmDiff.mpr (Or.inl ⟨split_contains W k ks fresh,joint_outside k t⟩)
    · intro hit; exact Or.inl ((ih unique).mpr hit)

private theorem atom_span (ss : List (Fin s)) (u : Signal s) :
    u∈span (ss.map fun j=>({j}:Signal s)) ↔ ∀i∈u,i∈ss := by
  constructor
  · intro hit i hi
    by_contra no
    apply absent i _ _ _ hit hi
    intro v hv inside
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
    exact no (Finset.mem_singleton.mp inside ▸ hj)
  · intro sub
    induction u using Finset.induction_on with
    | empty=>exact zero_span _
    | @insert j s fresh ih=>
      have head:=generator _ _ (List.mem_map.mpr ⟨j,sub j (Finset.mem_insert_self ..),rfl⟩ :
        {j}∈ss.map fun i=>({i}:Signal _))
      have tail:=ih fun i hi=>sub i (Finset.mem_insert_of_mem hi)
      have join:=span_add _ _ _ head tail
      have ins : ({j}:Signal _) ∆ s=insert j s := by
        ext y
        by_cases same : y=j <;> simp_all [Finset.mem_symmDiff]
      rwa [ins] at join

/-- Binary feasibility for any stage target, before enforcing one choice per
contact. Fresh internal junctions contribute no extra stage-only targets. -/
theorem stage_target (W : Wiring v c q) (ks : List (Fin q)) (nd : ks.Nodup) (u : Signal (v+c)) :
    code q u∈span (basis (cells W ks)) ↔ ∀i∈u,i∈stages W ks := by
  rw [span_normal,normal,strip W ks nd]
  let ss:=(stages W ks).map fun i=>({i}:Signal (v+c))
  have eq : (stages W ks).map (stageEdge q)=ss.map (code q) := by simp [ss,List.map_map,Function.comp_def]
  rw [eq,map_span _ code_empty (code_add q),Finset.mem_image]
  constructor
  · rintro ⟨t,ht,e⟩
    have same:=code_injective e
    exact same ▸ (atom_span _ t).mp ht
  · intro h; exact ⟨u,(atom_span _ u).mpr h,rfl⟩

/-- Equivalently every clause stage is present. Empty formulas pass the
binary span test. -/
theorem demand_iff (F : Formula n) :
    demand F∈span (basis (panel F)) ↔ ∀j : Fin F.length,0<(F.get j).length := by
  rw [demand,panel,stage_target (wiring F) (order F) (List.nodup_finRange _)]
  simp only [Finset.mem_univ,forall_const]
  constructor
  · intro all j
    have mem:=all (clauseStage (n+1) j)
    rcases List.mem_append.mp mem with a|b
    · obtain ⟨i,_,e⟩:=List.mem_map.mp a
      exact False.elim ((var_ne_clause i j) e)
    · obtain ⟨l,m,e⟩:=List.mem_map.mp b
      exact (occupied_iff F j).mp (clause_eq.mp e ▸ m)
  · intro all j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨i,(occupied_iff F i).mpr (all i),rfl⟩)

theorem candidates (F : Formula n) : (Fiber.scan (basis (panel F)) (demand F)).value.length=
    if ∀j : Fin F.length,0<(F.get j).length then 2^(usedNames F).length else 0 := by
  simp only [Fiber.count,formula_excess,gauss_iff,demand_iff]

/-- Exact materialized enumeration on the independently decoded standalone
file, in terms of the number of distinct numeric names in its source. -/
theorem raw_candidates (x : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse x=some p) :
    ∃P,Codec.parse (translate x)=some P ∧ (Fiber.scan (basis P.board) P.target).value.length=
      if ∀j : Fin p.formula.length,0<(p.formula.get j).length then 2^p.names.length else 0 := by
  refine ⟨publish p.formula,by simp [translate,parsed,Codec.roundtrip],?_⟩
  rw [published_board,published_target,candidates,←formula_excess,dense_excess x p parsed]

end PhysicalPnp.ClauseTwoTerminal.Rank
