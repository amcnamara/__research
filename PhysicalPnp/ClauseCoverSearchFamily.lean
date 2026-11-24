import PhysicalPnp.ClauseCoverSearchRaw
import PhysicalPnp.ClauseLinearWord
import PhysicalPnp.ClausePairBlindPinRaw

/-! The original variables of Scheder's six-row forcer form a binary-clause
backdoor of size at most the number of source variables, independently of the
number of source clauses. The bounded search receives only the public file
and that numerical budget. Clause order, literal order, sparse numeric names,
and the parser's choice of dense coordinates can all vary. -/
namespace PhysicalPnp.ClauseCoverSearchFamily

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseOccurrenceCycle (Source original)
open ClauseLinearCover (data formula)
open ClauseCoverSearch (Covers run search)
open ClauseLocalBlocks (Presentation packedNames)

def dataNames (n m : ℕ) : Finset (Fin (n+m*4)) := Finset.univ.image (data m)

theorem data_count (n m : ℕ) : (dataNames n m).card=n := by
  have inj : Function.Injective (@data n m) := fun _ _ h=>Sum.inl.inj ((ClauseLinearCover.index n m).injective h)
  simp [dataNames,Finset.card_image_of_injective _ inj]

private theorem covered_three {S : Finset (Fin n)} (a b c : Fin n × Bool) (hit : a.1∈S) :
    ([a,b,c].filter (fun l=>decide (l.1∉S))).length≤2 := by
  rw [List.filter_cons_of_neg (by simpa using hit)]
  exact List.length_filter_le _ [b,c]

theorem linear_cover (A : Source n m) : Covers (dataNames n m) (formula A) := by
  intro c mem
  obtain ⟨k,_,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hit
  apply covered_three
  exact Finset.mem_image.mpr ⟨(A k (ClauseLinearForcer.port j)).1,Finset.mem_univ _,rfl⟩

/-- A result for an arbitrary number of private switches and arbitrary signs,
including zero source variables or rows whenever the corresponding source exists. -/
theorem linear_search (A : Source n m) : (run n (formula A)).isSome=true ↔ ∃x,(original A).eval x=true := by
  constructor
  · intro hit
    obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨_,ClauseLinearCover.project_accepts A v.get (ClauseCoverSearch.sound _ _ _ found)⟩
  · rintro ⟨x,ok⟩
    exact ClauseCoverSearch.complete n _ _ (data_count n m).le (linear_cover A) _
      ((ClauseLinearCover.lift_accepts A x).mpr ok)

/-- The name type can be infinite before the parser packs its finite input. -/
def NamedCover [DecidableEq α] (S : Finset α) (F : CNF α) : Prop :=
  ∀ c∈F,(c.filter (fun l=>decide (l.1∉S))).length≤2

private theorem length_relabel [DecidableEq α] [DecidableEq β] (f : α→β) (s : Finset α) (t : Finset β)
    (agree : ∀i,f i∈t ↔ i∈s) (c : CNF.Clause α) :
    ((c.relabel f).filter (fun l=>decide (l.1∉t))).length=(c.filter (fun l=>decide (l.1∉s))).length := by
  simp only [CNF.Clause.relabel,List.filter_map,List.length_map,Function.comp_def,agree]

private theorem rename [DecidableEq α] [DecidableEq β] (f : α ↪ β) (s : Finset α) (F : CNF α)
    (h : NamedCover s F) : NamedCover (s.map f) (F.relabel f) := by
  intro c mem
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  rw [length_relabel f s _ (fun _=>Finset.mem_map' f)]
  exact h _ hd

private theorem permute_rows [DecidableEq α] (s : Finset α) {F G : CNF α} (p : List.Forall₂ List.Perm F G) :
    NamedCover s F ↔ NamedCover s G := by
  induction p with
  | nil => rfl
  | cons row _ ih =>
    simp only [NamedCover,List.forall_mem_cons] at ih ⊢
    rw [(row.filter _).length_eq,ih]

theorem covered_presentation (e : Fin n ≃ Fin d) (F : Formula n) (G : Formula d) (p : Presentation e F G)
    (s : Finset (Fin n)) (cover : Covers s F) : Covers (s.map e.toEmbedding) G := by
  obtain ⟨H,outer,inner⟩ := p
  apply (permute_rows _ inner).mp
  intro c hc
  exact rename e.toEmbedding s F cover c (outer.mem_iff.mpr hc)

/-- A cover may name unused numeric coordinates. Packing drops them. -/
def denseNames (F : CNF ℕ) (t : Finset ℕ) := Finset.univ.filter (fun i=>packedNames F i∈t)

theorem packed_cover (F : CNF ℕ) (t : Finset ℕ) (cover : NamedCover t F) :
    (denseNames F t).card≤t.card ∧ Covers (denseNames F t) (SpectralRawFormula.pack F).formula := by
  have agree (i) : packedNames F i∈t ↔ i∈denseNames F t := by simp [denseNames]
  refine ⟨Finset.card_le_card_of_injOn (packedNames F) (fun i hi=>(agree i).mpr hi)
    (packedNames F).injective.injOn,?_⟩
  intro c mem
  rw [←length_relabel (packedNames F) _ t agree]
  apply cover
  have appears : c.relabel (packedNames F)∈(SpectralRawFormula.pack F).formula.relabel (packedNames F) :=
    List.mem_map.mpr ⟨c,mem,rfl⟩
  exact (congrArg (fun H : CNF ℕ=>c.relabel (packedNames F)∈H) (SpectralRawFormula.restore F)).mp appears

theorem raw_on_cover (F : Formula n) (s : Finset (Fin n)) (cover : Covers s F)
    (e : Fin n ≃ Fin d) (G : Formula d) (p : Presentation e F G) (f : Fin d ↪ ℕ) (w : Word)
    (spelling : HistoryCNF.parse w=some (G.relabel f)) :
    (search s.card w).isSome=true ↔ HistoryCNF.BinarySAT w := by
  obtain ⟨bound,covers⟩ := packed_cover _ _
    (rename f _ G (covered_presentation e F G p s cover))
  simp only [Finset.card_map] at bound
  exact ClauseCoverSearch.on_cover _ w _ (by simp [SpectralRawFormula.parse,spelling]) _ bound covers

/-- The final criterion refers to the original source problem. The returned
model uses the public numeric names, even with noncanonical binary spellings. -/
theorem raw_presented (A : Source n m) (e : Fin (n+m*4) ≃ Fin d) (G : Formula d)
    (p : Presentation e (formula A) G) (f : Fin d ↪ ℕ) (w : Word)
    (spelling : HistoryCNF.parse w=some (G.relabel f)) :
    (search n w).isSome=true ↔ ∃x,(original A).eval x=true := by
  classical
  have alg := raw_on_cover _ _ (linear_cover A) e G p f w spelling
  rw [data_count] at alg
  refine alg.trans ?_
  simp only [HistoryCNF.BinarySAT,spelling,Option.some.injEq,exists_eq_left']
  constructor
  · rintro ⟨a,pass⟩
    have unpacked := (CNF.eval_relabel f a G).symm.trans pass
    exact ⟨_,ClauseLinearCover.project_accepts A _ ((ClausePairBlindPin.presented_eval e _ G p (a∘f)).symm.trans unpacked)⟩
  · rintro ⟨x,sat⟩
    let lifted := ClauseLinearCover.lift A x
    let y := lifted∘e.symm
    let a := Function.extend f y (fun _=>false)
    have restore : a∘f=y := Function.extend_comp f.injective _ _
    have inverse : y∘e=lifted := by funext i; simp [y]
    refine ⟨a,?_⟩
    rw [CNF.eval_relabel,restore,ClausePairBlindPin.presented_eval e _ G p,inverse]
    exact (ClauseLinearCover.lift_accepts A x).mpr sat

private theorem identity_presentation (F : Formula n) : Presentation (Equiv.refl _) F F := by
  refine ⟨F,?_,?_⟩
  · change (F.relabel id).Perm F
    simp
  · induction F with
    | nil => exact .nil
    | cons c F ih => exact .cons (.refl c) ih

/-- Both matched 35-site, 48-clause public files use the same depth-three
solver. The literal names or a witness to the cover are absent from its inputs. -/
theorem matched (yes : Bool) : (search 3 (ClauseLinearWord.cubeFile yes)).isSome=yes := by
  apply Bool.eq_iff_iff.mpr
  have result := raw_on_cover _ _ (linear_cover (ClauseLinearWord.cubeSource yes)) (Equiv.refl _)
    (ClauseLinearWord.cube yes) (identity_presentation _) Fin.valEmbedding _ (HistoryCNF.parse_serialize _)
  rw [data_count] at result
  exact result.trans (ClauseLinearWord.cube_correct yes)

end PhysicalPnp.ClauseCoverSearchFamily
