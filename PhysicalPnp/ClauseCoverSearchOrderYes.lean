import PhysicalPnp.ClauseCoverSearchOrderRaw
import PhysicalPnp.ClauseCoverSearchOrderUnused

/-! The satisfiable mate has the same failure for every order of its input
records. The theorem starts at the raw word and uses the public search depth. -/
namespace PhysicalPnp.ClauseCoverSearchOrder
open LocalReferenceSpin (Formula)
open Std.Sat (CNF)
open ClauseLocalBlocks (Presentation)
open SpectralRawFormula (pack)
open private rowPartner from PhysicalPnp.ClauseOccurrenceQuotientPacking
open private literal_names from PhysicalPnp.ClausePairBlindPinRaw
open private identity from PhysicalPnp.ClauseCoverSearchOrderRaw

/-- Each physical row uses exactly the same ordered three sites as one of
the independent triples. Within a row the literal signs may be arbitrary. -/
def Template (k : ℕ) (F : Formula (siteCount k)) :=
  (∀g : Fin (k+1),triple g∈F) ∧
    ∀c∈F,∃g : Fin (k+1),c.map Prod.fst=(triple g).map Prod.fst

theorem family_template (k : ℕ) (spare : Bool) : Template k (formula k spare) := by
  refine ⟨mounted k spare,?_⟩
  intro c hc
  rcases List.mem_append.mp hc with mc|mc
  · obtain ⟨g,_,rfl⟩ := List.mem_map.mp mc
    exact ⟨g.succ,rfl⟩
  · have mem := List.mem_map_of_mem (f:=List.map Prod.fst) mc
    rw [core_shape] at mem
    exact ⟨0,(List.mem_replicate.mp mem).2⟩

theorem template_full (k : ℕ) (F : Formula (siteCount k)) (shape : Template k F) : ClauseOccurrenceQuotient.Full F := by
  intro v
  obtain ⟨⟨g,j⟩,rfl⟩ := (finProdFinEquiv (m:=k+1) (n:=3)).surjective v
  exact ⟨triple g,shape.1 g,(triple_mem ..).mpr ⟨j,rfl⟩⟩

theorem presented_isolated (k : ℕ) (F : Formula (siteCount k)) (shape : Template k F)
    (e : Fin (siteCount k) ≃ Fin m) (G : Formula m) (view : Presentation e F G) :
    ∃W : Isolated G,W.rows.card=k+1 := by
  classical
  obtain ⟨H,outer,inner⟩ := view
  have back : List.Forall₂ List.Perm G H := List.Forall₂.flip (inner.imp (fun _ _ p=>p.symm))
  let On (g : Fin (k+1)) (v : Fin m) := ∃j : Fin 3,e (place g j)=v
  have unique {g h : Fin (k+1)} {v : Fin m} (left : On g v) (right : On h v) : g=h := by
    obtain ⟨i,hi⟩ := left
    obtain ⟨j,hj⟩ := right
    exact (place_eq (e.injective (hi.trans hj.symm))).1
  have coords (g : Fin (k+1)) (c : CNF.Clause (Fin (siteCount k))) (d : CNF.Clause (Fin m))
      (same : c.map Prod.fst=(triple g).map Prod.fst) (perm : (c.relabel e).Perm d) (v : Fin m) :
      v∈d.map Prod.fst ↔ On g v := by
    rw [←(perm.map Prod.fst).mem_iff]
    change v∈(c.relabel e.toEmbedding).map Prod.fst ↔ _
    rw [literal_names,same,List.mem_map]
    exact ⟨fun ⟨u,mem,eq⟩=>by obtain ⟨j,rfl⟩ := (triple_mem ..).mp mem; exact ⟨j,eq⟩,
      fun ⟨j,eq⟩=>⟨_,(triple_mem ..).mpr ⟨j,rfl⟩,eq⟩⟩
  have copy (g : Fin (k+1)) : ∃d∈G,((triple g).relabel e).Perm d :=
    rowPartner inner (outer.mem_iff.mp (List.mem_map.mpr ⟨_,shape.1 g,rfl⟩))
  choose rows inside perm using copy
  have location (g : Fin (k+1)) (v : Fin m) := coords g (triple g) (rows g) rfl (perm g) v
  have inj : Function.Injective rows := by
    intro g h same
    have mem := (location g _).mpr ⟨(0 : Fin 3),rfl⟩
    exact unique (v:=e (place g 0)) ⟨0,rfl⟩ ((location h _).mp (same ▸ mem))
  let W : Isolated G := {
    rows := Finset.univ.image rows
    present := by rintro _ hc; obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hc; exact inside g
    long := by
      rintro _ hc
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hc
      rw [←(perm g).length_eq]; simp [triple,CNF.Clause.relabel]
    unique := by
      rintro _ hc _ hd v cv dv
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hd
      exact congrArg rows (unique ((location g v).mp cv) ((location h v).mp dv))
    positive := by
      rintro _ hc l hl
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ((perm g).mem_iff.mpr hl)
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
      rfl
    localRows := by
      rintro _ hc d hd v cv dv
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨q,mq,pq⟩ := rowPartner back hd
      obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (outer.mem_iff.mpr mq)
      obtain ⟨h,hs⟩ := shape.2 c mc
      have pos := coords h c d hs pq.symm
      obtain rfl := unique ((location g v).mp cv) ((pos v).mp dv)
      have len := congrArg List.length hs
      refine ⟨fun u mem=>(location g u).mpr ((pos u).mp mem),?_⟩
      rw [pq.length_eq]
      simpa [CNF.Clause.relabel,triple] using (show 3≤c.length by simpa [triple] using (le_of_eq len.symm)) }
  exact ⟨W,by simp [W,Finset.card_image_of_injective _ inj]⟩

/-- This statement is independent of the chosen dense names, the ordering
of clauses or literals, and the accepted spelling of the numeric source. -/
theorem raw_miss (k t : ℕ) (budget : t≤k) (F : Formula (siteCount k)) (shape : Template k F)
    (e : Fin (siteCount k) ≃ Fin m) (G : Formula m) (view : Presentation e F G)
    (f : Fin m ↪ ℕ) (w : Word) (spelling : HistoryCNF.parse w=some (G.relabel f)) :
    ClauseCoverSearch.search t w=none ∧
    trace t (pack (G.relabel f)).formula=⟨none,6^t⟩ ∧ 6^t≤(ClauseCoverSearch.rawReport t w).work := by
  obtain ⟨d,packedView⟩ := ClauseOccurrenceQuotient.packed_as_presentation e F G view (template_full k F shape) f
  obtain ⟨W,size⟩ := presented_isolated k F shape d _ packedView
  have counted := miss t _ W (by omega)
  have no := congrArg ClauseEnergyPolynomial.Meter.value counted
  simp only [trace_value] at no
  have work := trace_le_work t (pack (G.relabel f)).formula
  rw [counted] at work
  have parsed : SpectralRawFormula.parse w=some (pack (G.relabel f)) := by simp [SpectralRawFormula.parse,spelling]
  refine ⟨by simp [ClauseCoverSearch.search,ClauseCoverSearch.load,parsed,no],counted,?_⟩
  simp only [ClauseCoverSearch.rawReport,ClauseLocalBlocks.parsePacked_value,parsed]
  exact work.trans (by omega)

theorem yes_miss (k t : ℕ) (budget : t≤k) : HistoryCNF.BinarySAT (word k true) ∧
    ClauseCoverSearch.search t (word k true)=none ∧ 6^t≤(ClauseCoverSearch.rawReport t (word k true)).work := by
  have h := raw_miss k t budget _ (family_template k true) (Equiv.refl _) _ (identity _) Fin.valEmbedding _
    (HistoryCNF.parse_serialize _)
  exact ⟨(raw_decision k true).mpr rfl,h.1,h.2.2⟩

theorem log_budget (k : ℕ) (large : 16≤k) (w : Word) (size : w.length+1≤128*(k+1)^2) :
    ClauseCoverSearch.depth w≤k := by
  have power (j : ℕ) (hj : 16≤j) : 128*(j+1)^2<2^(j+1) := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j large ih =>
      have step : 128*(j+2)^2≤128*(j+1)^2*2 := by nlinarith
      exact step.trans_lt (by simpa only [pow_succ (2:ℕ) (j+1)] using Nat.mul_lt_mul_of_pos_right ih (by decide : 0<2))
  apply Nat.le_of_lt_succ
  exact (Nat.log2_lt (by omega : w.length+1≠0)).mpr (size.trans_lt (power k large))

theorem log_miss (k : ℕ) (large : 16≤k) : let w := word k true
    HistoryCNF.BinarySAT w ∧ ClauseCoverSearch.search (ClauseCoverSearch.depth w) w=none ∧
      6^(ClauseCoverSearch.depth w)≤(ClauseCoverSearch.rawReport (ClauseCoverSearch.depth w) w).work := by
  apply yes_miss
  apply log_budget k large
  have digits : (siteCount k).size≤(k+1)*3 := Nat.size_le.mpr Nat.lt_two_pow_self
  have size := file_bits k true
  have addr := Nat.mul_le_mul_right (4*(k+8)) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 digits) 3)
  nlinarith

end PhysicalPnp.ClauseCoverSearchOrder
