import PhysicalPnp.ClauseTwoTerminalConflictWork
import PhysicalPnp.ClauseSyndromeAvoid

/-! The free terminal-parity fiber is empty or has size two to the nullity
of the unsigned, binary incidence matrix. The parameter can be measured by
ordinary Gaussian elimination on the four addresses of each switch. -/
namespace PhysicalPnp.ClauseTwoTerminal.Conflict

open ClauseSyndrome (Signal)
open ClauseSyndrome.Independent (mix)
open scoped symmDiff

def railOrder (m : ℕ) : Fin (m*2) ≃ Fin m × Bool :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv)

def columns (P : Public) := List.ofFn fun i : Fin (P.switches.length*2)=>signal P (railOrder _ i)

@[simp] theorem columns_length (P : Public) : (columns P).length=P.switches.length*2 := by simp [columns]

def index (P : Public) : Fin (columns P).length ≃ Rail P :=
  (finCongr (columns_length P)).trans (railOrder _)

private theorem col (P : Public) (i : Fin (columns P).length) :
    (columns P).get i=signal P (index P i) := by
  simp [columns,index,List.get_eq_getElem,finCongr]
  rfl

theorem flux_reindex (P : Public) (u : Signal (columns P).length) :
    flux P ((index P).finsetCongr u)=mix (columns P) u := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert j u fresh ih =>
    have toggle : insert j u={j} ∆ u := by simpa [ClauseWalsh.toggle,fresh] using ClauseWalsh.toggle_eq j u
    have add (a b : Signal (columns P).length) :
        (index P).finsetCongr (a ∆ b)=(index P).finsetCongr a ∆ (index P).finsetCongr b := by
      simp only [Equiv.finsetCongr_apply,Finset.map_eq_image]
      exact Finset.image_symmDiff _ _ (index P).injective
    rw [toggle,add,flux_add,ClauseSyndrome.Independent.mix_add,ih,ClauseSyndrome.Independent.mix_singleton,col]
    simp

theorem relaxed_count (P : Public) : (relaxed P Finset.univ).card=ClauseSyndrome.Avoid.count (columns P) [] P.target := by
  let e := (index P).finsetCongr
  have spec (u : Signal (columns P).length) : e u∈relaxed P Finset.univ ↔
      ClauseSyndrome.Avoid.Valid (columns P) [] P.target u := by
    rw [mem_relaxed]
    change (_ ∧ flux P ((index P).finsetCongr u)=_) ↔ _
    rw [flux_reindex]
    simp [ClauseSyndrome.Avoid.Valid,ClauseSyndrome.Avoid.Avoids]
  let eqv : {u // ClauseSyndrome.Avoid.Valid (columns P) [] P.target u} ≃ ↥(relaxed P Finset.univ) :=
    { toFun u:=⟨e u.val,(spec _).mpr u.property⟩
      invFun v:=⟨e.symm v.val,(spec _).mp (by rw [e.apply_symm_apply]; exact v.property)⟩
      left_inv _:=Subtype.ext (e.symm_apply_apply _)
      right_inv _:=Subtype.ext (e.apply_symm_apply _) }
  rw [ClauseSyndrome.Avoid.count_eq,Nat.card_congr eqv,Nat.card_eq_fintype_card,Fintype.card_coe]

/-- Number of incidence columns minus their binary rank. Loops and repeated
physical records are left in the matrix. -/
def nullity (P : Public) :=
  (columns P).length-(ParityBasis.compile (ClauseLocalAffine.lhs (ClauseSyndrome.Avoid.equations (columns P) P.target))).rank

theorem relaxed_size (P : Public) :
    (relaxed P Finset.univ).card=0 ∨ (relaxed P Finset.univ).card=2^nullity P := by
  rw [relaxed_count]
  simp only [ClauseSyndrome.Avoid.count,ClauseSyndrome.Avoid.tally]
  have zero : ClauseSyndrome.Avoid.pins (∅ : Signal (columns P).length)=[] := by simp [ClauseSyndrome.Avoid.pins]
  rw [zero]
  change (ClauseFrontierFlatCount.Rank.report (ClauseFrontierFlatCount.pinned _ [])).value=0 ∨ _
  rw [show ClauseFrontierFlatCount.pinned (ClauseSyndrome.Avoid.equations (columns P) P.target) [] = ClauseSyndrome.Avoid.equations (columns P) P.target by simp [ClauseFrontierFlatCount.pinned]]
  simp only [ClauseFrontierFlatCount.Rank.report,
    ParityBasis.Dense.report_eq,Nat.one_shiftLeft,nullity]
  split <;> simp

/-- At most four times two to the smaller of switch count and incidence
nullity, including failed children. No Gaussian calls are made by `report`. -/
theorem rank_nodes (P : Public) :
    (report P).nodes+1≤4*2^min P.switches.length (nullity P) := by
  have binary:=binary_nodes P P.switches.length Finset.univ
  have mass:=affine_nodes P P.switches.length Finset.univ
  change (run P _ _).nodes+1≤_
  by_cases small:P.switches.length≤nullity P
  · rw [min_eq_left small]
    rw [pow_succ] at binary
    omega
  · rw [min_eq_right (by omega)]
    have pos := Nat.two_pow_pos (nullity P)
    rcases relaxed_size P with empty|size
    · rw [empty] at mass; omega
    · rw [size] at mass; omega

theorem rank_work (P : Public) : (report P).work≤(4*2^min P.switches.length (nullity P))*nodeBound P :=
  (indexed P _ _).trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_succ _) (rank_nodes P)))

end PhysicalPnp.ClauseTwoTerminal.Conflict
