import PhysicalPnp.ClauseCoverSearchOrderCount

/-! On an unsatisfiable file, pairwise variable-disjoint long clauses force
branching for every order of clauses and literals. A one-site restriction
can touch at most one of the protected rows; all the others remain intact. -/
namespace PhysicalPnp.ClauseCoverSearchOrder
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseCoverSearch (run pivot choices)
open ClausePairBlindRestriction (row restrict)

structure Packing (F : Formula n) where
  rows : Finset (CNF.Clause (Fin n))
  present : ∀c∈rows,c∈F
  long : ∀c∈rows,3≤c.length
  unique : ∀c∈rows,∀d∈rows,∀v,v∈c.map Prod.fst → v∈d.map Prod.fst → c=d

private theorem kept (c : CNF.Clause (Fin n)) (i : Fin n) (b : Bool) (fresh : i∉c.map Prod.fst) :
    row i b c=some c := by
  have off (p : Fin n×Bool) (hp : p∈c) : p.1≠i := fun eq=>fresh (eq ▸ List.mem_map_of_mem hp)
  rw [row,if_neg (show (i,b)∉c from fun hit=>off (i,b) hit rfl),
    List.filter_eq_self.mpr (fun p hp=>decide_eq_true (off p hp))]

def after {F : Formula n} (W : Packing F) (i : Fin n) (b : Bool) : Packing (restrict F i b) where
  rows := W.rows.filter (fun c=>i∉c.map Prod.fst)
  present c hc := by
    obtain ⟨mem,fresh⟩ := Finset.mem_filter.mp hc
    exact List.mem_filterMap.mpr ⟨c,W.present c mem,kept c i b fresh⟩
  long c hc := W.long c (Finset.mem_filter.mp hc).1
  unique c hc d hd := W.unique c (Finset.mem_filter.mp hc).1 d (Finset.mem_filter.mp hd).1

theorem lose_one {F : Formula n} (W : Packing F) (i : Fin n) (b : Bool) : W.rows.card≤(after W i b).rows.card+1 := by
  have lost : (W.rows.filter (fun c=>i∈c.map Prod.fst)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro c hc d hd
    obtain ⟨mc,ic⟩ := Finset.mem_filter.mp hc
    obtain ⟨md,id⟩ := Finset.mem_filter.mp hd
    exact W.unique c mc d md i ic id
  have split := Finset.filter_card_add_filter_neg_card_eq_card (s:=W.rows) (fun c=>i∈c.map Prod.fst)
  change W.rows.card≤(W.rows.filter (fun c=>i∉c.map Prod.fst)).card+1
  omega

def move {F G : Formula n} (W : Packing F) (incl : F⊆G) : Packing G :=
  ⟨W.rows,fun c hc=>incl (W.present c hc),W.long,W.unique⟩

theorem rejected (k : ℕ) (F : Formula n) (unsat : ¬∃x,F.eval x=true) : run k F=none := by
  cases h : run k F with
  | none => rfl
  | some v => exact (unsat ⟨_,ClauseCoverSearch.sound k F v h⟩).elim

/-- Exact leaf count for the actual short-circuit recursion. The premise
only exhibits disjoint long clauses; the search gets the bare formula. -/
theorem full_tree (k : ℕ) (F : Formula n) (W : Packing F) (enough : k≤W.rows.card)
    (unsat : ¬∃x,F.eval x=true) : trace k F=⟨none,6^k⟩ := by
  induction k generalizing F with
  | zero =>
    have empty : ClauseCoverSearch.leaf F=none := rejected 0 F unsat
    simp [trace,empty]
  | succ k ih =>
    obtain ⟨c,mc⟩ := Finset.card_pos.mp (show 0<W.rows.card by omega)
    obtain ⟨sites,taken⟩ : ∃sites,pivot F=some sites := by
      cases h : pivot F with
      | some sites => exact ⟨sites,rfl⟩
      | none =>
        have tooShort := ClauseCoverSearch.narrow F h c (W.present c mc)
        have tooLong := W.long c mc
        omega
    have children (p : Fin n×Bool) : traceBranch (trace k) F p=⟨none,6^k⟩ := by
      have shrinks := lose_one W p.1 p.2
      have bad : ¬∃x,(restrict F p.1 p.2).eval x=true := by
        rintro ⟨x,hit⟩
        exact unsat ⟨_,(ClausePairBlindRestriction.eval_restrict F p.1 p.2 x).symm.trans hit⟩
      simp [traceBranch,ih _ (after W p.1 p.2) (by omega) bad]
    simp only [trace,taken]
    rw [first_none _ _ _ (fun p _=>children p),ClauseCoverSearch.choices_count taken,pow_succ,Nat.mul_comm]

theorem work_lower (k : ℕ) (F : Formula n) (W : Packing F) (enough : k≤W.rows.card)
    (unsat : ¬∃x,F.eval x=true) : 6^k≤(ClauseCoverSearch.report k F).work := by
  simpa only [full_tree k F W enough unsat] using trace_le_work k F

end PhysicalPnp.ClauseCoverSearchOrder
