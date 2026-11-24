import PhysicalPnp.TourSwitchRingTrial

/-! A numerical chart connects the concrete banks and flags to the original
graph vertices. The chart is a proof object; the executable trial reads
only its assembled tables. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open TourSwitchTranslation (Lane)
open TourSwitchTranslationExceptional (Witness)
open TourSwitchParse (Matrix Cover)
open TourSwitchRawBranch (Hamiltonian)

structure Binding (o : Layout n) (rs : Vector (Fin n) (b+1)) (s : ℕ) where
  numbering : Vertex b s ≃ Fin n
  actions : Actions b s
  names : ∀ i a, numbering (i,a)=lane o (rs.get i) a
  owners : ∀ i a, o.owner.get (numbering (i,a))=rs.get i
  distinct : rs.toList.Nodup
  moves : ∀ i a f, o.arrow f (numbering (i,a))=numbering (finRotate _ i,actions i f a)
  linked : ∀ i,TourSwitchExceptionalGraph.LinkedPair (actions i)

variable {o : Layout n} {rs : Vector (Fin n) (b+1)} (chart : Binding o rs s)

theorem Binding.cells (i : Fin (b+1)) (f : Bool) :
    TourSwitchMerge.Stores (asBank (assemble o rs s) i f) (chart.actions i f) := by
  intro a
  rw [assembled,tables_get,←chart.names,chart.moves]
  apply lookup_eq
  · intro a b same
    simp only [laneVector_get,←chart.names] at same
    exact congrArg Prod.snd (chart.numbering.injective same)
  · rw [laneVector_get,←chart.names]

theorem Binding.covered (f : Fin (b+1)→Bool) (ok : Certified A start o) :
    Cover A (chart.numbering.permCongr (coverPath chart.actions f)) := by
  intro v
  obtain ⟨⟨i,a⟩,rfl⟩ := chart.numbering.surjective v
  rw [ok.edges,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  change chart.numbering (finRotate _ i,chart.actions i (f i) a)=o.first.get _ ∨
    chart.numbering (finRotate _ i,chart.actions i (f i) a)=o.second.get _
  rw [←chart.moves]
  cases f i <;> simp [Layout.arrow]

theorem Binding.tour_iff (ok : Certified A start o) :
    Hamiltonian A ↔ ∃ f,(coverPath chart.actions f).IsCycleOn Set.univ := by
  constructor
  · rintro ⟨p,legal,cycle⟩
    obtain ⟨q,rfl⟩ := chart.numbering.permCongr.surjective p
    have row (i : Fin (b+1)) (a : Lane s) :
        (q (i,a)).1=finRotate _ i ∧
          ((q (i,a)).2=chart.actions i false a ∨ (q (i,a)).2=chart.actions i true a) := by
      have yes := (ok.edges _ _).mp (legal (chart.numbering (i,a)))
      simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply] at yes
      change _=o.arrow false _ ∨ _=o.arrow true _ at yes
      rw [chart.moves,chart.moves] at yes
      rcases yes with h|h
      · exact ⟨congrArg Prod.fst (chart.numbering.injective h),.inl (congrArg Prod.snd (chart.numbering.injective h))⟩
      · exact ⟨congrArg Prod.fst (chart.numbering.injective h),.inr (congrArg Prod.snd (chart.numbering.injective h))⟩
    have localChoice (i : Fin (b+1)) : ∃ f : Bool,∀a,(q (i,a)).2=chart.actions i f a := by
      apply TourSwitchExceptionalGraph.uniform_pair _ (chart.linked i)
      · intro x y h
        exact congrArg Prod.snd (q.injective (Prod.ext ((row i x).1.trans (row i y).1.symm) h))
      · exact fun a => (row i a).2
    choose f hf using localChoice
    have eq : q=coverPath chart.actions f := Equiv.ext (fun ⟨i,a⟩ => Prod.ext (row i a).1 (hf i a))
    exact ⟨f,eq ▸ (TourSwitchPresentation.conjugate_tour chart.numbering q).mp cycle⟩
  · rintro ⟨f,cycle⟩
    exact ⟨_,chart.covered f ok,(TourSwitchPresentation.conjugate_tour chart.numbering _).mpr cycle⟩

theorem Binding.writes (w : Witness) : output o rs w =
    List.ofFn (fun i => ((chart.numbering.permCongr (coverPath chart.actions (useFlags w))) i).val) := by
  apply List.ext_getElem
  · simp [output]
  · intro j hj _
    have jlt : j<n := by simpa [output] using hj
    let i : Fin n := ⟨j,jlt⟩
    obtain ⟨⟨h,a⟩,hi⟩ := chart.numbering.surjective i
    have to_ := output_at o rs w chart.distinct (chart.numbering (h,a)) h (chart.owners h a)
    rw [chart.moves,hi] at to_
    change (output o rs w)[j]?=some _ at to_
    rw [List.getElem?_eq_getElem hj] at to_
    rw [Option.some.inj to_]
    simp only [List.getElem_ofFn,Equiv.permCongr_apply]
    change _=((chart.numbering (coverPath chart.actions (useFlags w) (chart.numbering.symm i))).val)
    rw [←hi,Equiv.symm_apply_apply]
    rfl

end PhysicalPnp.TourSwitchRingDiscovery
