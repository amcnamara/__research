import PhysicalPnp.ClauseLinearFoldInverse

/-! Emit ordinary signed clauses in the actual physical name space. The
source order of equal clauses can change. Each proper source row reappears
once with its original three signed literals, up to permutation. Repeated
literals within a nonproper row are represented once and evaluate identically. -/
namespace PhysicalPnp.ClauseLinearFold.Inverse

open LocalReferenceSpin (Formula)
open ClauseOccurrenceCycle (Source original)
open ClauseLinearCover (data formula)
open ClauseLocalBlocks (Presentation)
open Std.Sat (CNF)
open private permute_after from PhysicalPnp.ClauseOccurrenceQuotientPresentation

def labels (n : ℕ) : List (Lit n) := (List.finRange n).flatMap fun i=>[(i,false),(i,true)]
def emit (s : Finset (Lit n)) : Clause n := (labels n).filter (fun l=>l∈s)
def decode (F : Formula n) : Formula n := (records F).map (fun z=>emit z.2)

private theorem labels_mem (l : Lit n) : l∈labels n := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp [labels]

private theorem labels_distinct (n : ℕ) : (labels n).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _=>by simp,(List.nodup_finRange n).imp ?_⟩
  intro x y different u hu v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> exact fun h=>different (congrArg Prod.fst h)

@[simp] theorem emit_mem (s : Finset (Lit n)) (l : Lit n) : l∈emit s ↔ l∈s := by simp [emit,labels_mem]

theorem list_order (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G) :
    (decode G).Perm (List.ofFn (fun k=>emit (sourceLiterals A e k))) := by
  let expected (k : Fin m) := (cloud e k,sourceLiterals A e k)
  have noDuplicates : Function.Injective expected := fun _ _ h=>cloud_injective e (congrArg Prod.fst h)
  have relation : (records G).Perm (List.ofFn expected) := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ (distinct_keys G)) (List.nodup_ofFn.mpr noDuplicates)).mpr
    intro r
    rw [record_iff A e G view,List.mem_ofFn]
    exact ⟨fun ⟨k,h⟩=>⟨k,h.symm⟩,fun ⟨k,h⟩=>⟨k,h.symm⟩⟩
  simpa only [decode,List.map_ofFn,Function.comp_def,expected] using relation.map (fun r=>emit r.2)

theorem proper_row (A : Source n m) (e : Fin (n+m*4)≃Fin d) (k : Fin m)
    (proper : Function.Injective (fun t=>(A k t).1)) : (emit (sourceLiterals A e k)).Perm (List.ofFn (externalLit A e k)) := by
  have unique : Function.Injective (externalLit A e k) := by
    intro i j eq
    exact proper (Sum.inl.inj ((ClauseLinearCover.index n m).injective (e.injective (congrArg Prod.fst eq))))
  apply (List.perm_ext_iff_of_nodup ((labels_distinct d).filter _) (List.nodup_ofFn.mpr unique)).mpr
  intro l
  change l∈emit (sourceLiterals A e k) ↔ l∈List.ofFn (externalLit A e k)
  simp only [emit_mem,sourceLiterals,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,true_and]

/-- Exact original truth value at every assignment of the returned external
names. Hidden names and originally unused external names can take either bit. -/
theorem eval_source (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G)
    (x : Fin d→Bool) : (decode G).eval x=(original A).eval (fun i=>x (e (data m i))) := by
  have term (k : Fin m) : (emit (sourceLiterals A e k)).eval x=true ↔
      CNF.Clause.eval (fun i=>x (e (data m i))) (List.ofFn (A k))=true := by
    simp only [CNF.Clause.eval,List.any_eq_true,emit_mem,sourceLiterals,Finset.mem_image,Finset.mem_univ,true_and,
      List.mem_ofFn]
    constructor
    · rintro ⟨_,⟨j,rfl⟩,yes⟩
      exact ⟨A k j,⟨j,rfl⟩,yes⟩
    · rintro ⟨_,⟨j,rfl⟩,yes⟩
      exact ⟨externalLit A e k j,⟨j,rfl⟩,yes⟩
  apply Bool.eq_iff_iff.mpr
  have order := list_order A e G view
  constructor
  · intro pass
    apply List.all_eq_true.mpr
    rintro _ member
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp member
    exact (term k).mp (List.all_eq_true.mp pass _ (order.mem_iff.mpr (List.mem_ofFn.mpr ⟨k,rfl⟩)))
  · intro pass
    apply List.all_eq_true.mpr
    rintro _ member
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp (order.mem_iff.mp member)
    exact (term k).mpr (List.all_eq_true.mp pass _ (List.mem_ofFn.mpr ⟨k,rfl⟩))

theorem original_model (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G)
    (x : Fin d→Bool) (model : G.eval x=true) : (decode G).eval x=true := by
  rw [eval_source A e G view]
  exact ClauseLinearCover.project_accepts A (x∘e) ((ClausePairBlindPin.presented_eval e _ G view x).symm.trans model)

theorem extension (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G)
    (x : Fin d→Bool) (good : (decode G).eval x=true) :
    ∃y,G.eval y=true ∧ ∀i,y (e (data m i))=x (e (data m i)) := by
  let orig (i : Fin n) := x (e (data m i))
  let restored := ClauseLinearCover.lift A orig
  have ok := (ClauseLinearCover.lift_accepts A orig).mpr ((eval_source A e G view x).symm.trans good)
  refine ⟨restored∘e.symm,?_,fun i=>by simp [restored,orig,ClauseLinearCover.lift_data]⟩
  rw [ClausePairBlindPin.presented_eval e _ G view]
  have same : (restored∘e.symm)∘e=restored := by funext i; simp
  rwa [same]

/-- Actual sparse public names, not merely the existence of an isomorphic
instance. A dense output address maps back to exactly its numeric input name. -/
theorem raw_names (A : Source n m) (full : ClauseOccurrenceQuotient.Full (formula A))
    (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G) (f : Fin d↪ℕ)
    (w : Word) (parsed : HistoryCNF.parse w=some (G.relabel f)) :
    ∃p : SpectralRawFormula.Packed,∃q : Fin (n+m*4)≃Fin p.names.length,SpectralRawFormula.parse w=some p ∧
      (∀i,p.names.get (q i)=f (e i)) ∧ (records p.formula).length=m ∧
      (∀z,z∈records p.formula ↔ ∃k,z=(cloud q k,sourceLiterals A q k)) ∧
      (decode p.formula).Perm (List.ofFn (fun k=>emit (sourceLiterals A q k))) := by
  let p := SpectralRawFormula.pack (G.relabel f)
  obtain ⟨q,eq,back⟩ := ClauseOccurrenceQuotient.packing_names G (ClauseOccurrenceQuotient.full_presented e _ G view full) f
  obtain ⟨H,outer,inner⟩ := permute_after e _ G view q
  have display : Presentation (e.trans q) (formula A) p.formula := by
    refine ⟨H,?_,eq ▸ inner⟩
    simpa only [Equiv.coe_refl,CNF.relabel_id] using outer
  exact ⟨p,e.trans q,by simp [SpectralRawFormula.parse,parsed,p],fun i=>congrFun back (e i),
    record_count A _ _ display,record_iff A _ _ display,list_order A _ _ display⟩

end PhysicalPnp.ClauseLinearFold.Inverse
