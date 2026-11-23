import PhysicalPnp.ClauseImplicationTernaryCoverRepair

/-! A single clause on three distinct names can satisfy either choice at
each of two specified sites by setting a third literal. With one clause per
scope, this applies to the actual grouped tables and to every ordered pair
tested by the projected implication reader. -/
namespace PhysicalPnp.ClausePairFlat

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalAffine (Bits Block Hull)
open ClauseLocalBlocks (scope fiber groups)
open ClauseImplicationTernaryCover (named blockEdges detect pairs)
open private fiber_read splice from PhysicalPnp.ClauseAffineScopeLimit

/-- Duplicate literals are allowed. Only the number of different names in
a clause matters for the two-coordinate observation. -/
def Three (F : Formula n) := ∀c∈F,(scope c).card=3

theorem three_of_proper (F : Formula n) (proper : ∀c∈F,(c.map Prod.fst).Nodup ∧ c.length=3) : Three F := by
  intro c mem
  simp only [scope,List.toFinset_card_of_nodup (proper c mem).1,List.length_map,(proper c mem).2]

private theorem literal_at (c : CNF.Clause (Fin n)) (w : Fin n) (mem : w∈scope c) :
    ∃b,(w,b)∈c := by
  obtain ⟨⟨v,b⟩,present,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  exact ⟨b,eq ▸ present⟩

theorem clause_pair (c : CNF.Clause (Fin n)) (size : 3≤(scope c).card)
    (u v : Fin n) (distinct : u≠v) (a b : Bool) :
    ∃x : Bits n,c.eval x=true ∧ x u=a ∧ x v=b := by
  have small : ({u,v} : Finset (Fin n)).card<(scope c).card := lt_of_le_of_lt Finset.card_le_two (by omega)
  obtain ⟨w,mem,fresh⟩ := Finset.exists_mem_not_mem_of_card_lt_card small
  have different : w≠u ∧ w≠v := by simpa using fresh
  obtain ⟨s,inClause⟩ := literal_at c w mem
  let x : Bits n := fun i=>if i=u then a else if i=v then b else s
  refine ⟨x,List.any_eq_true.mpr ⟨(w,s),inClause,?_⟩,by simp [x],by simp [x,distinct.symm]⟩
  simp [x,different.1,different.2]

/-- Every pair of different, actually exposed sites in every source block
supports all four assignments, with the existential completion allowed to
depend on the chosen block and the chosen row. -/
theorem four_pairs (F : Formula n) (distinct : (F.map scope).Nodup) (width : Three F)
    (B : Block n) (present : B∈groups F) (u v : Fin n) (hu : u∈B.address) (hv : v∈B.address)
    (ne : u≠v) (a b : Bool) : named B u v a b=true := by
  apply (ClauseImplicationTernaryCover.named_iff B u v hu hv a b).mpr
  obtain ⟨s,key,small,rfl⟩ := (ClauseLocalBlocks.group_mem F B).mp present
  obtain ⟨c,mem,rfl⟩ := (ClauseLocalBlocks.key_mem F s).mp key
  obtain ⟨x,ok,p,q⟩ := clause_pair c (width c mem).ge u v ne a b
  exact ⟨x,(ClauseLocalBlocks.build_read F _ small x).trans ((fiber_read F distinct c mem x).trans ok),p,q⟩

theorem no_edges (F : Formula n) (distinct : (F.map scope).Nodup) (width : Three F) : detect F=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨u,v⟩ hit
  obtain ⟨B,mem,edge⟩ := List.mem_flatMap.mp hit
  obtain ⟨hu,hv,ne,off⟩ := (ClauseImplicationTernaryCover.blockEdges_iff B u v).mp edge
  exact Bool.noConfusion (off.symm.trans (four_pairs F distinct width B mem u v hu hv ne true false))

theorem no_cycles (F : Formula n) (distinct : (F.map scope).Nodup) (width : Three F) : pairs F=[] := by
  simp [pairs,no_edges F distinct width]

/-- The affine hull of a single disjunction containing two different names
is full even if either literal occurs repeatedly. -/
private theorem splice_two (c : CNF.Clause (Fin n)) (size : 2≤(scope c).card) (x : Bits n) :
    ∃a b d,c.eval a=true ∧ c.eval b=true ∧ c.eval d=true ∧ ClauseLocalAffine.xor3 a b d=x := by
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1<(scope c).card by omega)
  obtain ⟨p,up⟩ := literal_at c u hu
  obtain ⟨q,vq⟩ := literal_at c v hv
  let short : CNF.Clause (Fin n) := [(u,p),(v,q)]
  have lift (y : Bits n) (ok : short.eval y=true) : c.eval y=true := by
    obtain ⟨l,mem,bit⟩ := List.any_eq_true.mp ok
    have inClause : l∈c := by
      rcases (show l=(u,p) ∨ l=(v,q) by simpa [short] using mem) with rfl|rfl
      · exact up
      · exact vq
    exact List.any_eq_true.mpr ⟨l,inClause,bit⟩
  obtain ⟨a,b,d,ha,hb,hd,same⟩ := splice short (by simpa [short] using ne) (Nat.le_refl 2) x
  exact ⟨a,b,d,lift a ha,lift b hb,lift d hd,same⟩

theorem unrestricted (F : Formula n) (distinct : (F.map scope).Nodup) (width : Three F) :
    ClauseAffineFixedPoint.Unrestricted (groups F) := by
  intro x
  apply (ClauseLocalAffine.system_iff _ x).mpr
  intro B mem
  obtain ⟨s,key,small,rfl⟩ := (ClauseLocalBlocks.group_mem F B).mp mem
  obtain ⟨c,hc,rfl⟩ := (ClauseLocalBlocks.key_mem F s).mp key
  let t := ClauseLocalBlocks.build (scope c) small (fiber F (scope c))
  have hull (v : Bits n) (good : c.eval v=true) : Hull t.table.get (t.localWord v) :=
    ClauseLocalAffine.hull_of_mem _ _ ((ClauseLocalBlocks.build_read F _ small v).trans
      ((fiber_read F distinct c hc v).trans good))
  have size : 2≤(scope c).card := by rw [width _ hc]; decide
  obtain ⟨a,b,d,ha,hb,hd,rfl⟩ := splice_two c size x
  exact ClauseLocalAffine.hull_closed _ _ _ _ (hull a ha) (hull b hb) (hull d hd)

end PhysicalPnp.ClausePairFlat
