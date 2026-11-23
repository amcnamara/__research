import PhysicalPnp.ClauseTriplePinsBoard
import PhysicalPnp.ParityGuardBinaryFormula

/-! All independently programmable ternary clamp replies use one board
size and one energy threshold determined solely by n. Each mounted parity
has strength one or two. The known completion reads the bit as an energy
change of exactly eight, without searching the remaining spins. -/
namespace PhysicalPnp.ClauseTriplePins

namespace Binary

abbrev Site (n : ℕ) := ParityGuardBinaryFormula.Board n (n.choose 3)
def settings (P : Program n 3) : Site n→Bool := ParityGuardBinaryFormula.program (formula P) (n.choose 3)
def threshold (n : ℕ) := ParityGuardBinaryFormula.threshold n (n.choose 3)
def reading (n : ℕ) (bits : Site n→Bool) (v : Fin (n+1)→Bool) :=
  ParityGuardBinaryFormula.run n (n.choose 3) bits v

def FeasibleAt (n : ℕ) (bits : Site n→Bool) (S : Finset (Fin n)) :=
  ∃v,reading n bits v=threshold n ∧ ∀j∈addresses S,v j=false

theorem read_iff (P : Program n 3) (v : Fin (n+1)→Bool) :
    reading n (settings P) v=threshold n ↔ v 0=true ∧ (formula P).eval (Fin.tail v)=true := by
  rw [reading,settings,ParityGuardBinaryFormula.run_program]
  exact ParityGuardBinaryFormula.at_threshold_iff _ (fun c h=>(width P c h).le) (clause_budget P) v

theorem feasible (P : Program n 3) (S : Finset (Fin n)) : FeasibleAt n (settings P) S ↔ Feasible (formula P) S := by
  rw [←board_iff]
  unfold FeasibleAt BoardFeasible
  simp only [read_iff,ParityGuardFormula.zero_iff _ (fun c h=>(width P c h).le)]

theorem query (P : Program n 3) (s : Position n 3) : FeasibleAt n (settings P) s.val ↔ P s=false :=
  (feasible ..).trans (query_iff P s)

theorem small (P : Program n 3) (S : Finset (Fin n)) (h : S.card<3) : FeasibleAt n (settings P) S :=
  (feasible ..).mpr (smaller P S h)

theorem size (n : ℕ) : Fintype.card (Site n)≤32*n.choose 3*(n+1)^3+16*n.choose 3+1 :=
  ParityGuardBinaryFormula.budget n (n.choose 3)

/-- The only failed clause under the maximal completion is the queried clause itself, if installed. -/
theorem violations (P : Program n k) (s : Position n k) :
    EqualityChainCut.violations (formula P) (completion s.val)=if P s then 1 else 0 := by
  have failure (t : Position n k) : (!((clause t).eval (completion s.val)))=decide (t=s) := by
    have pass : (clause t).eval (completion s.val)=true ↔ t≠s := by
      rw [clause_iff]
      simp only [completion,decide_eq_true_eq,←Finset.not_subset]
      have same : t.val⊆s.val ↔ t=s :=
        ⟨fun sub=>Subtype.ext (Finset.eq_of_subset_of_card_le sub (s.property.trans t.property.symm).le),
          fun eq=>eq ▸ Finset.Subset.refl _⟩
      exact not_congr same
    cases h : (clause t).eval (completion s.val) <;> by_cases eq : t=s <;> simp_all
  let selected := (positions n k).filter P
  have preds : (fun t : Position n k=> !((clause t).eval (completion s.val)))=(fun t=>decide (t=s)) := funext failure
  change ((selected.map clause).filter (fun c=> !c.eval (completion s.val))).length=_
  rw [List.filter_map,List.length_map]
  change (selected.filter (fun t=> !((clause t).eval (completion s.val)))).length=_
  rw [preds,List.filter_eq,List.length_replicate,List.count_eq_of_nodup ((positions_nodup n k).filter P)]
  simp [selected]

theorem direct_read (P : Program n 3) (s : Position n 3) :
    reading n (settings P) (Fin.cons true (completion s.val))=threshold n+(if P s then 8 else 0) := by
  rw [reading,settings,ParityGuardBinaryFormula.run_program,
    ParityGuardBinaryFormula.active _ (fun c h=>(width P c h).le) (clause_budget P),violations]
  cases h : P s <;> simp [threshold]

/-- Allow pins on any physical spins, including the guard. -/
def Pattern (n : ℕ) (bits : Site n→Bool) (no yes : Finset (Fin (n+1))) :=
  ∃v,reading n bits v=threshold n ∧ (∀i∈no,v i=false) ∧ (∀i∈yes,v i=true)

private def dataPart (S : Finset (Fin (n+1))) := Finset.univ.filter (fun i : Fin n=>i.succ∈S)

private theorem data_size (S : Finset (Fin (n+1))) : (dataPart S).card≤S.card := by
  rw [←addresses_card]
  apply Finset.card_le_card
  intro j mem
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp mem
  exact (Finset.mem_filter.mp hi).2

theorem pattern_small (P : Program n 3) (no yes : Finset (Fin (n+1))) (smallNo : no.card<3) :
    Pattern n (settings P) no yes ↔ 0∉no ∧ Disjoint no yes := by
  constructor
  · rintro ⟨v,hit,off,on⟩
    have guard := ((read_iff P v).mp hit).1
    exact ⟨fun mem=>Bool.noConfusion (guard.symm.trans (off _ mem)),Finset.disjoint_left.mpr
      (fun i a b=>Bool.noConfusion ((off i a).symm.trans (on i b)))⟩
  · rintro ⟨guard,apart⟩
    have k := (data_size no).trans_lt smallNo
    have valid := (completion_iff P _).mpr ((feasible_iff P _).mp (smaller P _ k))
    let x := completion (dataPart no)
    refine ⟨Fin.cons true x,(read_iff P _).mpr (by simpa [x] using valid),?_,?_⟩
    · intro i mem
      induction i using Fin.cases with
      | zero => exact (guard mem).elim
      | succ i => simpa [x,completion,dataPart] using mem
    · intro i mem
      induction i using Fin.cases with
      | zero => rfl
      | succ i => simpa [x,completion,dataPart] using (show i.succ∉no from fun h=>Finset.disjoint_left.mp apart h mem)

end Binary
end PhysicalPnp.ClauseTriplePins
