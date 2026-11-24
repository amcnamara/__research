import PhysicalPnp.ClauseMixedCover
import PhysicalPnp.ClauseQuotientCoverSearch

/-! Every long row includes either the common pivot or a site joined to it
by both directed public implications. Detecting those equalities guarantees
a one-site cover after quotienting even if the detector finds more ties. -/
namespace PhysicalPnp.ClauseMixedCover

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseCoverSearchOrder (siteCount place core)
open ClauseOccurrenceCycle (implication)
open ClauseImplicationTriangles (arcs mem_arcs)
open ClauseQuotientCoverSearch (ties)
open ClauseEqualityQuotient (rep)
open ClauseLocalBlocks (Presentation)
open private arcs_presented from PhysicalPnp.ClauseOccurrenceQuotientPresentation
open private identity_presentation from PhysicalPnp.ClauseCoverSearchFamily

/-- A checkable sufficient condition on the public rows. -/
def Central (F : Formula n) (h : Fin n) : Prop := ∀c∈F,c.length≤2 ∨ c.length=3 ∧
  ∃i∈c.map Prod.fst,i=h ∨ (i,h)∈arcs F ∧ (h,i)∈arcs F

private theorem drop_name (c : CNF.Clause (Fin n)) (h : Fin n) (small : c.length≤3) (appears : h∈c.map Prod.fst) :
    (c.filter (fun l=>decide (l.1∉({h} : Finset (Fin n))))).length≤2 := by
  let keep (l : Fin n × Bool) := decide (l.1∉({h} : Finset (Fin n)))
  have shorter : (c.filter keep).length≠c.length := by
    intro equal
    obtain ⟨l,mem,name⟩ := List.mem_map.mp appears
    have good := (List.length_filter_eq_length_iff.mp equal) l mem
    simp [keep,name] at good
  have bound := List.length_filter_le keep c
  change (c.filter keep).length≤2
  omega

theorem central_cover (F : Formula n) (h : Fin n) (central : Central F h) :
    ClauseCoverSearch.Covers {rep (ties F) h} (ClauseQuotientCoverSearch.contract F) := by
  let label := rep (ties F)
  intro d hd
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hd
  change ((c.relabel label).filter (fun l=>decide (l.1∉({label h} : Finset (Fin n))))).length≤2
  have len : (c.relabel label).length=c.length := List.length_map ..
  rcases central c mem with small|⟨three,i,member,near⟩
  · exact (List.length_filter_le ..).trans (len ▸ small)
  · apply drop_name _ _ ((len.trans three).le)
    have same : label i=label h := by
      rcases near with rfl|⟨forth,back⟩
      · rfl
      · exact ClauseEqualityQuotient.model_agrees _ _ _ (ClauseQuotientCoverSearch.reciprocal F i h forth back)
    obtain ⟨l,ml,eq⟩ := List.mem_map.mp member
    rw [←same,←eq]
    exact List.mem_map.mpr ⟨(label l.1,l.2),List.mem_map.mpr ⟨l,ml,rfl⟩,rfl⟩

private theorem partner {F G : Formula n} (p : List.Forall₂ List.Perm F G) {d} (hd : d∈G) :
    ∃c∈F,c.Perm d := by
  induction p with
  | nil => simp at hd
  | cons pair _ ih =>
    rcases List.mem_cons.mp hd with rfl|tail
    · exact ⟨_,List.mem_cons_self,pair⟩
    · obtain ⟨c,h,p⟩ := ih tail
      exact ⟨c,List.mem_cons_of_mem _ h,p⟩

theorem central_presented (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m) (p : Presentation e F G)
    (h : Fin n) (central : Central F h) : Central G (e h) := by
  have transfer := arcs_presented e F G p
  obtain ⟨H,outer,rows⟩ := p
  intro d mem
  obtain ⟨b,hb,order⟩ := partner rows mem
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (outer.mem_iff.mpr hb)
  have len : d.length=c.length := order.length_eq.symm.trans (List.length_map ..)
  rcases central c mc with short|⟨three,i,mi,near⟩
  · exact Or.inl (len ▸ short)
  · refine Or.inr ⟨len.trans three,e i,(order.map Prod.fst).mem_iff.mp ?_,?_⟩
    · obtain ⟨l,ml,rfl⟩ := List.mem_map.mp mi
      exact List.mem_map.mpr ⟨(e l.1,l.2),List.mem_map.mpr ⟨l,ml,rfl⟩,rfl⟩
    · exact near.elim (fun eq=>Or.inl (congrArg e eq)) (fun ⟨a,b⟩=>Or.inr ⟨(transfer ..).mpr a,(transfer ..).mpr b⟩)

theorem central (k : ℕ) (yes : Bool) : Central (formula k yes) (hub k) := by
  intro c mc
  rcases List.mem_append.mp mc with added|old
  · obtain ⟨i,_,member⟩ := List.mem_flatMap.mp added
    have both : (place i.succ 0,hub k)∈arcs (formula k yes) ∧ (hub k,place i.succ 0)∈arcs (formula k yes) :=
      ⟨(mem_arcs ..).mpr (.inl (block_mem k yes i (by simp [block,implication]))),
       (mem_arcs ..).mpr (.inl (block_mem k yes i (by simp [block,implication])))⟩
    have wide (b : Bool) : (uniform i.succ b).length=3 ∧ ∃j∈(uniform i.succ b).map Prod.fst,
        j=hub k ∨ (j,hub k)∈arcs (formula k yes) ∧ (hub k,j)∈arcs (formula k yes) :=
      ⟨by simp [uniform],place i.succ 0,List.mem_map_of_mem (List.mem_ofFn.mpr ⟨0,rfl⟩ : (place i.succ 0,b)∈_),.inr both⟩
    simp only [block,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl
    · exact .inr (wide true)
    · exact .inr (wide false)
    · exact .inl (by simp [implication])
    · exact .inl (by simp [implication])
  · have inShape := List.mem_map_of_mem (f:=List.map Prod.fst) old
    rw [ClauseCoverSearchOrder.core_shape] at inShape
    have shape := (List.mem_replicate.mp inShape).2
    exact .inr ⟨by simpa using congrArg List.length shape,hub k,by simp [shape,hub],.inl rfl⟩

theorem quotient_cover (k : ℕ) (yes : Bool) : ClauseCoverSearch.Covers {rep (ties (formula k yes)) (hub k)}
    (ClauseQuotientCoverSearch.contract (formula k yes)) := central_cover _ _ (central k yes)

theorem decision (k : ℕ) (yes : Bool) : (ClauseQuotientCoverSearch.run 1 (formula k yes)).isSome=yes := by
  apply Bool.eq_iff_iff.mpr
  exact (ClauseQuotientCoverSearch.on_cover 1 _ {_} (by simp) (quotient_cover k yes)).trans (models k yes)

/-- Use only the raw file and depth one after any input relabeling and
row/literal permutations, including the dense renumbering by the parser. -/
theorem raw_presented (k : ℕ) (yes : Bool) (e : Fin (siteCount k) ≃ Fin d) (G : Formula d)
    (p : Presentation e (formula k yes) G) (f : Fin d ↪ ℕ) (w : Word)
    (parsed : HistoryCNF.parse w=some (G.relabel f)) : (ClauseQuotientCoverSearch.search 1 w).isSome=yes := by
  classical
  obtain ⟨d,display⟩ := ClauseOccurrenceQuotient.packed_as_presentation e _ G p (full k yes) f
  have found : SpectralRawFormula.parse w=some (SpectralRawFormula.pack (G.relabel f)) := by simp [SpectralRawFormula.parse,parsed]
  have guarantee := ClauseQuotientCoverSearch.raw_on_cover 1 w _ found {_} (by simp)
    (central_cover _ _ (central_presented d _ _ display _ (central k yes)))
  apply Bool.eq_iff_iff.mpr
  rw [guarantee,←models k yes]
  simp only [HistoryCNF.BinarySAT,parsed,Option.some.injEq,exists_eq_left']
  constructor
  · rintro ⟨a,pass⟩
    exact ⟨_,(ClausePairBlindPin.presented_eval e _ G p (a∘f)).symm.trans ((CNF.eval_relabel f a G).symm.trans pass)⟩
  · rintro ⟨x,pass⟩
    let y := x∘e.symm
    let a := Function.extend f y (fun _=>false)
    have back : a∘f=y := Function.extend_comp f.injective _ _
    have undo : y∘e=x := by funext i; simp [y]
    exact ⟨a,(CNF.eval_relabel f a G).trans (back ▸ (ClausePairBlindPin.presented_eval e _ G p y).trans (undo ▸ pass))⟩

theorem raw_decision (k : ℕ) (yes : Bool) : (ClauseQuotientCoverSearch.search 1 (word k yes)).isSome=yes :=
  raw_presented k yes (Equiv.refl _) _ (identity_presentation _) Fin.valEmbedding _ (HistoryCNF.parse_serialize _)

end PhysicalPnp.ClauseMixedCover
