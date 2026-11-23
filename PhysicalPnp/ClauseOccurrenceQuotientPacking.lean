import PhysicalPnp.ClauseOccurrenceQuotientPresentation
import PhysicalPnp.ClauseOverlapLadderIncidence

/-! A dense parser may permute every numeric name. When all declared sites
occur, its numbering is an actual bijection, including after an arbitrary
sparse injective naming and independent row/literal permutations. -/
namespace PhysicalPnp.ClauseOccurrenceQuotient

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseOccurrenceCycle
open ClauseLocalBlocks (Presentation)
open SpectralRawFormula (pack)
open private permute_after from PhysicalPnp.ClauseOccurrenceQuotientPresentation

def Full (F : Formula n) := ∀ i : Fin n, ∃ c∈F,i∈c.map Prod.fst

private theorem rowPartner {F G : Formula n} (p : List.Forall₂ List.Perm F G) {c : CNF.Clause (Fin n)}
    (hc : c∈F) : ∃d∈G,c.Perm d := by
  induction p with
  | nil => simp at hc
  | cons pair _ ih =>
    rcases List.mem_cons.mp hc with rfl|tail
    · exact ⟨_,List.mem_cons_self,pair⟩
    · obtain ⟨d,mem,h⟩ := ih tail
      exact ⟨d,List.mem_cons_of_mem _ mem,h⟩

theorem full_presented (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m) (p : Presentation e F G)
    (full : Full F) : Full G := by
  obtain ⟨H,outer,rows⟩ := p
  intro v
  obtain ⟨i,rfl⟩ := e.surjective v
  obtain ⟨c,mem,hc⟩ := full i
  have placed : c.relabel e∈H := outer.mem_iff.mp (List.mem_map.mpr ⟨c,mem,rfl⟩)
  obtain ⟨d,hd,pair⟩ := rowPartner rows placed
  refine ⟨d,hd,(pair.map Prod.fst).mem_iff.mp ?_⟩
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,rfl⟩

theorem full_occurrence (A : Source n m) (full : Full (original A)) : Full (formula A) := by
  have mounted (t : Tag m) : row A t∈formula A := List.mem_ofFn.mpr ⟨tagIndex m t,by simp⟩
  intro v
  obtain ⟨s,rfl⟩ := (siteIndex n m).surjective v
  rcases s with i|p|p
  · obtain ⟨c,mc,hit⟩ := full i
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mc
    obtain ⟨l,ml,eq⟩ := List.mem_map.mp hit
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp ml
    refine ⟨_,mounted (.inr (.inl (j,t))),?_⟩
    change data m i∈_
    simp [row,implication,origin,eq]
  · exact ⟨_,mounted (.inr (.inr (.inl p))),by simp [row,implication,clone]⟩
  · exact ⟨_,mounted (.inr (.inr (.inl p))),by simp [row,implication,relay]⟩

theorem full_ladder (a d : ClauseOverlapLadder.Word b) : Full (ClauseOverlapLadder.formula a d) := by
  let L := ClauseOverlapLadder.half false a
  let R := ClauseOverlapLadder.half true d
  have split : ClauseOverlapLadder.formula a d=L++R := by
    simp [L,R,ClauseOverlapLadder.formula,ClauseOverlapLadder.half,ClauseOverlapLadder.groups,ClauseOverlapLadder.compile]
  intro v
  rw [split]
  have yes (used : ClauseOverlapLadder.Appears L v ∨ ClauseOverlapLadder.Appears R v) :
      ∃c∈L++R,v∈c.map Prod.fst := by
    rcases used with ⟨c,mc,h⟩|⟨c,mc,h⟩
    · exact ⟨c,List.mem_append_left _ mc,h⟩
    · exact ⟨c,List.mem_append_right _ mc,h⟩
  apply yes
  obtain ⟨s,rfl⟩ := (ClauseOverlapLadder.index b).surjective v
  rcases s with i|h|h
  · exact Or.inl ((ClauseOverlapLadder.half_sites ..).mpr (Or.inl ⟨i,rfl⟩))
  · exact Or.inl ((ClauseOverlapLadder.half_sites ..).mpr (Or.inr ⟨h,rfl⟩))
  · exact Or.inr ((ClauseOverlapLadder.half_sites ..).mpr (Or.inr ⟨h,rfl⟩))

private theorem inject_relabel (f : α ↪ β) : Function.Injective (CNF.relabel f) := by
  apply List.map_injective_iff.mpr
  apply List.map_injective_iff.mpr
  rintro ⟨i,p⟩ ⟨j,q⟩ eq
  have h : i=j := f.injective (congrArg Prod.fst eq)
  have hits : p=q := congrArg Prod.snd eq
  exact Prod.ext h hits

/-- Exhibit the actual correspondence induced by dense occurrence packing.
The two formula lists agree position for position under this bijection. -/
theorem packing_names (G : Formula m) (full : Full G) (f : Fin m ↪ ℕ) :
    ∃d : Fin m ≃ Fin (pack (G.relabel f)).names.length,
    G.relabel d=(pack (G.relabel f)).formula ∧ (pack (G.relabel f)).names.get∘d=f := by
  let F := G.relabel f
  let keys := (pack F).names
  have used (i : Fin m) : f i∈keys := by
    obtain ⟨c,mc,hi⟩ := full i
    obtain ⟨l,ml,h⟩ := List.mem_map.mp hi
    exact h ▸ SpectralRawFormula.member F (c.relabel f) (f l.1,l.2)
      (List.mem_map.mpr ⟨c,mc,rfl⟩) (List.mem_map.mpr ⟨l,ml,rfl⟩)
  let d (i : Fin m) : Fin keys.length := ⟨keys.idxOf (f i),List.idxOf_lt_length_iff.mpr (used i)⟩
  have back (i : Fin m) : keys.get (d i)=f i := List.idxOf_get (d i).isLt
  have inject : Function.Injective d :=
    fun i j h=>f.injective ((back i).symm.trans ((congrArg keys.get h).trans (back j)))
  have surject : Function.Surjective d := by
    intro j
    have present := List.get_mem keys j
    change keys.get j∈(SpectralRawFormula.occurrences F).dedup at present
    obtain ⟨c,mc,hc⟩ := List.mem_flatMap.mp (List.mem_dedup.mp present)
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mc
    obtain ⟨lit,hit,eq⟩ := List.mem_map.mp hc
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hit
    refine ⟨u.1,(ClauseLocalBlocks.packedNames F).injective ?_⟩
    exact (back u.1).trans eq
  let e := Equiv.ofBijective d ⟨inject,surject⟩
  have inv : (ClauseLocalBlocks.packedNames F)∘e=f := funext back
  refine ⟨e,?_,inv⟩
  apply inject_relabel (ClauseLocalBlocks.packedNames F)
  rw [CNF.relabel_relabel,inv]
  exact (SpectralRawFormula.restore F).symm

theorem packed_as_presentation (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m)
    (p : Presentation e F G) (full : Full F) (f : Fin m ↪ ℕ) :
    ∃d : Fin n ≃ Fin (pack (G.relabel f)).names.length,
      Presentation d F (pack (G.relabel f)).formula := by
  obtain ⟨d,eq,_⟩ := packing_names G (full_presented e F G p full) f
  obtain ⟨H,outer,inner⟩ := permute_after e F G p d
  refine ⟨e.trans d,H,?_,eq ▸ inner⟩
  simpa only [Equiv.coe_refl,CNF.relabel_id] using outer

end PhysicalPnp.ClauseOccurrenceQuotient
