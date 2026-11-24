import PhysicalPnp.ClauseCoverSearchOrder
import PhysicalPnp.GroundReadoutBinaryUnused

/-! A surviving long positive clause defeats the specific binary-leaf
candidate when every clause on any of its sites stays long. One restricted
site can disturb at most one member of a disjoint family of such clauses. -/
namespace PhysicalPnp.ClauseCoverSearchOrder
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseCoverSearch (pivot)
open ClausePairBlindRestriction (row restrict)
open private kept from PhysicalPnp.ClauseCoverSearchOrder

structure Isolated (F : Formula n) extends Packing F where
  positive : ∀c∈rows,∀l∈c,l.2=true
  localRows : ∀c∈rows,∀d∈F,∀v,v∈c.map Prod.fst → v∈d.map Prod.fst →
    d.map Prod.fst⊆c.map Prod.fst ∧ 3≤d.length

private theorem row_subset {d r : CNF.Clause (Fin n)} {v : Fin n} {b : Bool} (survive : row v b d=some r) : r⊆d := by
  unfold row at survive
  split at survive
  · contradiction
  · cases survive
    intro l hl
    exact (List.mem_filter.mp hl).1

def isolatedAfter {F : Formula n} (W : Isolated F) (i : Fin n) (b : Bool) : Isolated (restrict F i b) where
  toPacking := after W.toPacking i b
  positive c hc := W.positive c (Finset.mem_filter.mp hc).1
  localRows := by
    intro c hc r hr v cv rv
    obtain ⟨mc,off⟩ := Finset.mem_filter.mp hc
    obtain ⟨d,hd,survive⟩ := List.mem_filterMap.mp hr
    obtain ⟨inside,long⟩ := W.localRows c mc d hd v cv (List.map_subset _ (row_subset survive) rv)
    have same := kept d i b (fun hit=>off (inside hit))
    rw [same] at survive
    cases survive
    exact ⟨inside,long⟩

private theorem leaf_rejects {F : Formula n} (W : Isolated F) (c : CNF.Clause (Fin n)) (hc : c∈W.rows) :
    ClauseCoverSearch.leaf F=none := by
  have fails (x : Fin n→Bool) (off : ∀i∈c.map Prod.fst,x i=false) : F.eval x=false := by
    apply Bool.eq_false_iff.mpr
    intro pass
    obtain ⟨l,mem,onLit⟩ := List.any_eq_true.mp (List.all_eq_true.mp pass c (W.present c hc))
    have bit := off l.1 (List.mem_map_of_mem mem)
    have sign := W.positive c hc l mem
    simp [bit,sign] at onLit
  cases n with
  | zero => simp [ClauseCoverSearch.leaf,fails _ (fun _ _=>rfl)]
  | succ n =>
    let cs := F.flatMap (ClausePairProbe.lower 0)
    cases found : GroundReadoutBinarySolver.solve cs with
    | none => change (GroundReadoutBinarySolver.solve cs).filter _=none; simp [found]
    | some v =>
      have zero (i : Fin (n+1)) (hi : i∈c.map Prod.fst) : v.get i=false := by
        apply GroundReadoutBinarySolver.solve_false_closed cs i _ v found
        intro x hx q mq
        obtain ⟨d,md,inside⟩ := List.mem_flatMap.mp mq
        refine (ClausePairProbe.lower_iff 0 d _).mpr (fun short=>?_) q inside
        have fresh : i∉d.map Prod.fst := fun mem=>by have long := (W.localRows c hc d md i hi mem).2; omega
        have original := (ClausePairProbe.lower_iff 0 d x).mp
          (fun a ma=>hx a (List.mem_flatMap.mpr ⟨d,md,ma⟩)) short
        rw [←ClausePairBlindRestriction.eval_row,kept d i false fresh]
        exact original
      change (GroundReadoutBinarySolver.solve cs).filter _=none
      simp [found,Option.filter,fails _ zero]

/-- Count all leaves through the real short circuit, including on satisfiable files. -/
theorem miss (k : ℕ) (F : Formula n) (W : Isolated F) (enough : k<W.rows.card) :
    trace k F=⟨none,6^k⟩ := by
  induction k generalizing F with
  | zero =>
    obtain ⟨c,mc⟩ := Finset.card_pos.mp enough
    simp [trace,leaf_rejects W c mc]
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
      let Q := isolatedAfter W p.1 p.2
      have shrinks := lose_one W.toPacking p.1 p.2
      have positive : k<Q.rows.card := by change k<(after W.toPacking p.1 p.2).rows.card; omega
      simp [traceBranch,ih _ Q positive]
    simp only [trace,taken]
    rw [first_none _ _ _ (fun p _=>children p),ClauseCoverSearch.choices_count taken,pow_succ,Nat.mul_comm]

end PhysicalPnp.ClauseCoverSearchOrder
