import PhysicalPnp.VerifierMaskHornNormalize

/-! Deleting clauses can remove coordinates during packing. The injection
back to the old names shows this never increases the required deletion
budget. Tautology removal also preserves satisfiability, so it preserves
every previous success at the same budget. -/
namespace PhysicalPnp.VerifierMaskHornNormalize
open Std.Sat
open SpectralRawFormula (pack)
open VerifierMaskHornRecovery (HornAfter)
open VerifierMaskHornGraph

private theorem names_subset (G F : CNF ℕ) (sub : G⊆F) : (pack G).names⊆(pack F).names := by
  intro i hi
  obtain ⟨c,hc,row⟩:=List.mem_flatMap.mp (List.mem_dedup.mp hi)
  obtain ⟨l,hl,rfl⟩:=List.mem_map.mp row
  exact SpectralRawFormula.member F c l (sub hc) hl

private theorem packed_key (F : CNF ℕ) : Function.Injective (pack F).names.get :=
  List.nodup_iff_injective_get.mp (List.nodup_dedup _)

theorem deletion_mono (G F : CNF ℕ) (sub : G⊆F) (D : Finset (Fin (pack F).names.length))
    (o : Fin (pack F).names.length→Bool) (good : HornAfter (pack F).formula D o) :
    ∃ D' o',HornAfter (pack G).formula D' o' ∧ D'.card≤D.card := by
  classical
  let small:=pack G
  let big:=pack F
  have contains (i : Fin small.names.length) : ∃j,big.names.get j=small.names.get i :=
    List.mem_iff_get.mp (names_subset G F sub (List.get_mem _ _))
  choose embed back using contains
  have injective : Function.Injective embed := fun i j eq=>packed_key G ((back i).symm.trans ((congrArg big.names.get eq).trans (back j)))
  let D':=Finset.univ.filter (fun i=>embed i∈D)
  have count : D'.card≤D.card := by
    rw [←Finset.card_image_of_injective D' injective]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    simpa [D'] using hi
  refine ⟨D',o∘embed,?_,count⟩
  intro c hc
  have fromSmall : c.relabel small.names.get∈G := by
    rw [←SpectralRawFormula.restore G]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  have inBig : c.relabel small.names.get∈big.formula.relabel big.names.get := by
    simpa [big,SpectralRawFormula.restore] using sub fromSmall
  obtain ⟨old,present,match_⟩:=List.mem_map.mp inBig
  have literal : Function.Injective (fun l : Fin big.names.length×Bool=>(big.names.get l.1,l.2)) :=
    fun _ _ eq=>Prod.ext (packed_key F (congrArg (fun p : ℕ×Bool=>p.1) eq)) (congrArg (fun p : ℕ×Bool=>p.2) eq)
  have translated : (c.relabel embed).relabel big.names.get=c.relabel small.names.get := by
    simp only [CNF.Clause.relabel,List.map_map,Function.comp_def,back]
  have same : old=c.relabel embed := (List.map_injective_iff.mpr literal) (match_.trans translated.symm)
  have limit:=good (c.relabel embed) (same ▸ present)
  simpa [CNF.Clause.relabel,List.countP_map,D',Function.comp_def] using limit

theorem cover_mono (G F : CNF ℕ) (sub : G⊆F) (k : ℕ)
    (cover : ∃C,Covers (edges (pack F).formula) C ∧ C.card≤(pack F).names.length+k) :
    ∃C,Covers (edges (pack G).formula) C ∧ C.card≤(pack G).names.length+k := by
  obtain ⟨C,ok,budget⟩:=cover
  obtain ⟨oldSize,horn⟩:=cover_decode _ C ok
  obtain ⟨D',o',good,count⟩:=deletion_mono G F sub (deletions C) (orientation C) horn
  have valid:=ofDeletion_covered _ D' o' good
  refine ⟨_,valid,?_⟩
  rw [(cover_decode _ _ valid).1,deletions_ofDeletion]
  omega

theorem preserves_success (k : ℕ) (x : Word) (hit : (VerifierMaskHornSelect.recover k x).isSome=true) :
    (recover k x).isSome=true := by
  cases parsed : HistoryCNF.parse x with
  | none=>simp [VerifierMaskHornSelect.recover,SpectralRawFormula.parse,parsed] at hit
  | some F=>
    have pp : SpectralRawFormula.parse x=some (pack F) := by simp [SpectralRawFormula.parse,parsed]
    obtain ⟨yes,cover⟩:=(VerifierMaskHornSelect.raw_iff pp).1 hit
    apply (on_parse k x F parsed).2
    exact ⟨(SpectralRawFormula.sat_iff F).2 yes,cover_mono _ F (fun _ h=>(List.mem_filter.mp h).1) k cover⟩

/-- Every ordinary positive instance found before padding is found under
the same budget after any number of padded rows, including colliding names. -/
theorem preserves_padded (r k : ℕ) (x : Word) (hit : (VerifierMaskHornSelect.recover k x).isSome=true) :
    (recover k (VerifierMaskHornPadding.pad r x)).isSome=true :=
  (pad_invariant r k x).trans (preserves_success k x hit)

end PhysicalPnp.VerifierMaskHornNormalize
