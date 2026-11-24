import PhysicalPnp.ClauseMixedCoverQuotient
import PhysicalPnp.ClauseCoverSearchOrderRaw
import PhysicalPnp.ClauseQuotientCoverWork

/-! Compare the two metered public readers on the same connected, mixed-sign
file. A binary-leaf search uses its full six-way tree on the no member. The
reader that first tests for equalities needs depth one for either member. -/
namespace PhysicalPnp.ClauseMixedCover

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseCoverSearchOrder (siteCount place core Packing)
open ClauseLocalBlocks (Presentation scope)
open SpectralRawFormula (pack)
open private rowPartner from PhysicalPnp.ClauseOccurrenceQuotientPacking
open private encoded_shape from PhysicalPnp.ClauseOverlapLadderShape

theorem matched_bits (k : ℕ) : (word k true).length=(word k false).length := by
  rw [word,word,encoded_shape,encoded_shape]; exact congrArg _ (matched_shape k)

private theorem row_shape (k : ℕ) (yes : Bool) (c : CNF.Clause (Fin (siteCount k))) (mem : c∈formula k yes) :
    c.length≤2 ∨ ∃g : Fin (k+1),c.map Prod.fst=[place g 0,place g 1,place g 2] := by
  rcases List.mem_append.mp mem with filler|base
  · obtain ⟨i,_,row⟩ := List.mem_flatMap.mp filler
    simp only [block,List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl|rfl|rfl|rfl
    · exact .inr ⟨_,rfl⟩
    · exact .inr ⟨_,rfl⟩
    · exact .inl (by simp [ClauseOccurrenceCycle.implication])
    · exact .inl (by simp [ClauseOccurrenceCycle.implication])
  · have h := List.mem_map_of_mem (f:=List.map Prod.fst) base
    rw [ClauseCoverSearchOrder.core_shape] at h
    exact .inr ⟨0,(List.mem_replicate.mp h).2⟩

/-- Before contracting, one deletion per block is necessary and sufficient,
including one for the core. -/
theorem original_minimum (k : ℕ) (yes : Bool) :
    (∃s,s.card=k+1 ∧ ClauseCoverSearch.Covers s (formula k yes)) ∧
    ∀s,ClauseCoverSearch.Covers s (formula k yes) → k+1≤s.card := by
  let first (g : Fin (k+1)) := place g 0
  let S := Finset.univ.image first
  have inject : Function.Injective first := fun _ _ eq=>(ClauseCoverSearchOrder.place_eq eq).1
  refine ⟨⟨S,by simp [S,Finset.card_image_of_injective _ inject],?_⟩,?_⟩
  · intro c hc
    rcases row_shape k yes c hc with small|⟨g,shape⟩
    · exact (List.length_filter_le ..).trans small
    · have seen : first g∈c.map Prod.fst := by simp [first,shape]
      obtain ⟨l,ml,eq⟩ := List.mem_map.mp seen
      have selected : l.1∈S := Finset.mem_image.mpr ⟨g,Finset.mem_univ _,eq.symm⟩
      let keep (l : Fin (siteCount k)×Bool) := decide (l.1∉S)
      have short : (c.filter keep).length≠c.length := by
        intro same
        have kept := List.length_filter_eq_length_iff.mp same l ml
        simp [keep,selected] at kept
      have width : c.length=3 := by simpa using congrArg List.length shape
      have upper := List.length_filter_le keep c
      change (c.filter keep).length≤2
      omega
  · apply ClauseCoverSearchFamily.matching_lower (fun g=>uniform g true) (fun g=>uniform_mem k yes g true)
      (fun _=>by simp [uniform])
    intro g h diff
    apply Finset.disjoint_left.mpr
    intro v vg vh
    obtain ⟨a,ea⟩ := (ClauseCoverSearchOrder.triple_mem g v).mp (List.mem_toFinset.mp vg)
    obtain ⟨b,eb⟩ := (ClauseCoverSearchOrder.triple_mem h v).mp (List.mem_toFinset.mp vh)
    exact diff (ClauseCoverSearchOrder.place_eq (ea.trans eb.symm)).1

private theorem old_subset (k : ℕ) (yes : Bool) : ClauseCoverSearchOrder.formula k yes⊆formula k yes := by
  intro c mc
  rcases List.mem_append.mp mc with old|base
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp old
    exact uniform_mem k yes i.succ true
  · exact List.mem_append_right _ base

private theorem select_rows (F G : Formula n) (offered : ∀c∈F,∃d∈G,c.Perm d) :
    ∃J : Formula n,List.Forall₂ List.Perm F J ∧ J⊆G := by
  induction F with
  | nil => exact ⟨[],.nil,List.nil_subset G⟩
  | cons c F ih =>
    obtain ⟨d,md,perm⟩ := offered c List.mem_cons_self
    obtain ⟨J,rows,incl⟩ := ih (fun r hr=>offered r (List.mem_cons_of_mem _ hr))
    exact ⟨d::J,.cons perm rows,List.cons_subset.mpr ⟨md,incl⟩⟩

/-- The original positive-triple packing survives adding the negative rows,
ties, arbitrary row and literal permutations, and arbitrary site bijections. -/
theorem presented_packing (k : ℕ) (yes : Bool) (e : Fin (siteCount k) ≃ Fin m) (G : Formula m)
    (p : Presentation e (formula k yes) G) : ∃W : Packing G,W.rows.card=k+1 := by
  obtain ⟨H,outer,inner⟩ := p
  let old := ClauseCoverSearchOrder.formula k yes
  have copy (c : CNF.Clause (Fin m)) (mc : c∈old.relabel e) : ∃d∈G,c.Perm d := by
    obtain ⟨src,ms,rfl⟩ := List.mem_map.mp mc
    exact rowPartner inner (outer.mem_iff.mp (List.mem_map.mpr ⟨src,old_subset k yes ms,rfl⟩))
  obtain ⟨J,perm,incl⟩ := select_rows _ _ copy
  obtain ⟨W,count⟩ := ClauseCoverSearchOrder.presentation_packing k yes e J ⟨_,.refl _,perm⟩
  exact ⟨ClauseCoverSearchOrder.move W incl,count⟩

theorem presented_tree (k t : ℕ) (budget : t≤k+1) (e : Fin (siteCount k) ≃ Fin m) (G : Formula m)
    (p : Presentation e (formula k false) G) : ClauseCoverSearchOrder.trace t G=⟨none,6^t⟩ := by
  obtain ⟨W,number⟩ := presented_packing k false e G p
  apply ClauseCoverSearchOrder.full_tree t G W (number ▸ budget)
  rintro ⟨x,h⟩
  rw [ClausePairBlindPin.presented_eval e _ _ p] at h
  exact Bool.noConfusion ((models k false).mp ⟨_,h⟩)

theorem metered (k : ℕ) (yes : Bool) (e : Fin (siteCount k) ≃ Fin m) (G : Formula m)
    (p : Presentation e (formula k yes) G) (f : Fin m ↪ ℕ) (w : Word)
    (parsed : HistoryCNF.parse w=some (G.relabel f)) :
    (ClauseQuotientCoverSearch.rawReport 1 w).value.isSome=yes ∧
    (ClauseQuotientCoverSearch.rawReport 1 w).work≤6144*(w.length+1)^5 := by
  refine ⟨by rw [ClauseQuotientCoverSearch.raw_value]; exact raw_presented k yes e G p f w parsed,?_⟩
  have cost := ClauseQuotientCoverSearch.raw_work 1 w
  have powers : (w.length+1)^3≤(w.length+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  simp only [pow_one,ClauseCoverSearch.nodeCost] at cost
  omega

/-- Both costs start with the same raw no word. The two reports charge the
repository's indexed/list model, including parsing and dense packing. -/
theorem raw_comparison (k : ℕ) (e : Fin (siteCount k) ≃ Fin m) (G : Formula m)
    (p : Presentation e (formula k false) G) (f : Fin m ↪ ℕ) (w : Word)
    (parsed : HistoryCNF.parse w=some (G.relabel f)) :
    6^(k+1)≤(ClauseCoverSearch.rawReport (k+1) w).work ∧
    (ClauseQuotientCoverSearch.rawReport 1 w).value.isSome=false ∧
    (ClauseQuotientCoverSearch.rawReport 1 w).work≤6144*(w.length+1)^5 := by
  refine ⟨?_,metered k false e G p f w parsed⟩
  obtain ⟨d,view⟩ := ClauseOccurrenceQuotient.packed_as_presentation e _ G p (full k false) f
  have counted := presented_tree k (k+1) (le_refl _) d _ view
  have work := ClauseCoverSearchOrder.trace_le_work (k+1) (pack (G.relabel f)).formula
  rw [counted] at work
  have ok : SpectralRawFormula.parse w=some (pack (G.relabel f)) := by simp [SpectralRawFormula.parse,parsed]
  simp only [ClauseCoverSearch.rawReport,ClauseLocalBlocks.parsePacked_value,ok]
  exact work.trans (by omega)

end PhysicalPnp.ClauseMixedCover
