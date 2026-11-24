import PhysicalPnp.ClauseFrontierForestControlOrder
import PhysicalPnp.ClauseFrontierForestControlShape
import PhysicalPnp.ClauseFrontierForestSearch
import PhysicalPnp.ClauseOccurrenceQuotientPacking

/-! Preservation of the witnessed overlap structure under numeric name
allocation. The actual raw reader takes its certified branch on every
spelling of the ordered clauses with injective names. -/
namespace PhysicalPnp.ClauseFrontierForestControl
open Std.Sat
open LocalReferenceSpin (Formula)
open ClauseFrontierAffine (residual constraints)
open ClauseFrontierForest
open ClauseFrontierFlatCount (space failureCount)
open ClauseLocalAffine (Equation)
open ClauseLocalBlocks (scope)

theorem full (n : ℕ) (yes : Bool) : ClauseOccurrenceQuotient.Full (formula n yes) := by
  intro i
  have known:=all_exposed n yes i
  rw [ClauseFrontierAffine.exposed,residual_all,List.mem_dedup,List.mem_flatMap] at known
  exact known

/-- A valid order proved on the full cube stays valid after any variable
map and any affine restrictions on the target. Target assignments pull back
to source assignments and unchanged literal signs preserve every failed row. -/
theorem transport_order (G : Formula a) (f : Fin a→Fin b) (es : List (Equation b))
    (good : ValidOrder (failureCount []) G) : ValidOrder (failureCount es) (G.relabel f) := by
  induction G with
  | nil=>trivial
  | cons c G ih=>
    obtain ⟨first,tail⟩:=good
    refine ⟨?_,ih tail⟩
    rcases first with rfl|⟨d,dm,ear⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨d.relabel f,List.mem_map.mpr ⟨d,dm,rfl⟩,?_⟩
      apply (ear_contains _ fails _ (query_exact es) _ _ _).mpr
      intro j jm x _ child other
      obtain ⟨h,hm,rfl⟩:=List.mem_map.mp jm
      have covers:=(ear_contains _ fails _ (query_exact ([] : List (Equation a))) _ _ _).mp ear
      exact (mem_fails ..).mpr (by
        rw [CNF.Clause.eval_relabel]
        apply (mem_fails ..).mp (covers h hm (x ∘ f) (by simp [space]) ?_ ?_)
        · exact (mem_fails ..).mpr (by simpa only [CNF.Clause.eval_relabel] using (mem_fails ..).mp child)
        · exact (mem_fails ..).mpr (by simpa only [CNF.Clause.eval_relabel] using (mem_fails ..).mp other))

private theorem only_wide (G : Formula a) (wide : ∀c∈G,3<(scope c).card) : residual G=G := by
  simpa only [List.nil_append] using ClauseFrontierAffine.residual_append [] G
    (by simp [ClauseLocalBlocks.Narrow]) (by simp [ClauseLocalBlocks.ByScopeAffine,ClauseLocalBlocks.fiber,
      ClauseLocalAffine.Closed]) wide

theorem named_plan (n : ℕ) (yes : Bool) (e : Fin (width n) ↪ Fin m) :
    (plan ((formula n yes).relabel e)).certified=true := by
  have wide' : ∀c∈(formula n yes).relabel e,3<(scope c).card := by
    intro c mem
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp mem
    rw [ClauseLocalBlocks.scope_relabel,Finset.card_map]
    exact all_wide n yes d hd
  rw [plan,only_wide _ wide',prepare_certified]
  exact transport_order _ e _ (order_valid n yes [])

theorem named_model (n : ℕ) (yes : Bool) (e : Fin (width n) ≃ Fin m) (x : Fin m→Bool) :
    ((formula n yes).relabel e).eval x=true ↔ yes=true ∧ x=fun _=>true := by
  rw [CNF.eval_relabel,model]
  apply and_congr_right
  intro _
  constructor
  · intro eq; funext i
    obtain ⟨j,rfl⟩:=e.surjective i
    exact congrFun eq j
  · rintro rfl; rfl

theorem named_minimum (n : ℕ) (yes : Bool) (e : Fin (width n) ≃ Fin m) :
    minimum ((formula n yes).relabel e)=if yes then 1 else 0 := by
  have cert : (plan ((formula n yes).relabel e)).certified=true := named_plan n yes e.toEmbedding
  rw [(minimum_spec ((formula n yes).relabel e)).2 cert]
  have mem (x : Fin m→Bool) : x∈models ((formula n yes).relabel e) ↔ yes=true ∧ x=fun _=>true := by
    change x∈Finset.univ.filter _ ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact named_model n yes e x
  cases yes with
  | false=>
    have empty := Finset.eq_empty_of_forall_not_mem (fun x h=>Bool.noConfusion ((mem x).mp h).1)
    rw [empty]; rfl
  | true=>
    have one : models ((formula n true).relabel e)={fun _=>true} := by
      ext x; simp only [mem x,Finset.mem_singleton,true_and,eq_self]
    simp [one]

/-- All accepted spellings are covered, including redundant high zeroes
in binary names. Both decisions are reached by the certified forest branch. -/
theorem raw_certified (n : ℕ) (yes : Bool) (f : Fin (width n) ↪ ℕ)
    (w : Word) (parsed : HistoryCNF.parse w=some ((formula n yes).relabel f)) :
    ∃ p,SpectralRawFormula.parse w=some p ∧ (plan p.formula).certified=true ∧
      minimum p.formula=(if yes then 1 else 0) ∧ (raw w).isSome=yes := by
  let G:=formula n yes
  let p:=SpectralRawFormula.pack (G.relabel f)
  obtain ⟨e,rename,_⟩:=ClauseOccurrenceQuotient.packing_names G (full n yes) f
  have input : SpectralRawFormula.parse w=some p := by simp [SpectralRawFormula.parse,parsed,p,G]
  have named : (formula n yes).relabel e=p.formula := rename
  refine ⟨p,input,named ▸ named_plan n yes e.toEmbedding,named ▸ named_minimum n yes e,?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [raw_verdict,HistoryCNF.binarySATLanguage_correct,SpectralRawFormula.parse_sat]
  constructor
  · rintro ⟨r,hit,x,sat⟩
    obtain rfl : p=r := Option.some.inj (input.symm.trans hit)
    rw [←named] at sat
    exact ((named_model n yes e x).mp sat).1
  · intro on
    refine ⟨p,input,fun _=>true,?_⟩
    rw [←named]
    exact (named_model n yes e _).mpr ⟨on,rfl⟩

theorem file (n : ℕ) (yes : Bool) :
    ∃ p,SpectralRawFormula.parse (HistoryCNF.serialize (formula n yes))=some p ∧
      (plan p.formula).certified=true ∧ minimum p.formula=(if yes then 1 else 0) ∧
      (raw (HistoryCNF.serialize (formula n yes))).isSome=yes := by
  exact raw_certified n yes ⟨Fin.val,Fin.val_injective⟩ _ (HistoryCNF.parse_serialize _)

end PhysicalPnp.ClauseFrontierForestControl
