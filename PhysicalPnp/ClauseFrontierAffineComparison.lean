import PhysicalPnp.ClauseFrontierAffineMixed
import PhysicalPnp.ClauseFrontierOrderSearch

/-! Compare two executable readers on the same growing ordinary CNF.
At the split following all left-hand inputs and their common control, each
remaining word identifies a distinct live branch of the no-merge reader. -/
namespace PhysicalPnp.ClauseFrontierAffine.Mixed

open ClauseLocalAffine
open ClauseFrontierOrder (decision mix)

def prefixSites (n : ℕ) := common n :: (List.finRange (n+2)).map (side 0)

private theorem distinct (n : ℕ) : (prefixSites n).Nodup := by
  rw [prefixSites,List.nodup_cons]
  refine ⟨?_,(List.nodup_finRange _).map (fun i j he=>(side_eq ..).mp he |>.2)⟩
  simp [eq_comm (a:=common n)]

@[simp] theorem left_in (i : Fin (n+2)) : side 0 i∈(prefixSites n).toFinset := by simp [prefixSites]
@[simp] theorem right_out (i : Fin (n+2)) : side 1 i∉(prefixSites n).toFinset := by
  simp [prefixSites,side,common]
@[simp] theorem common_in (n : ℕ) : common n∈(prefixSites n).toFinset := by simp [prefixSites]

def seed (u : Bits n) := store n (Fin.cons true (Fin.cons false u)) false

private theorem accepted (u : Bits n) : decision (formula n true) (prefixSites n).toFinset (seed u) (seed u)=true := by
  rw [decision,ClauseFrontierOrder.mix_same,models]
  simp [seed]

private theorem exclusive (x : Bits (width n)) (u v : Bits n)
    (hu : decision (formula n true) (prefixSites n).toFinset x (seed u)=true)
    (hv : decision (formula n true) (prefixSites n).toFinset x (seed v)=true) : u=v := by
  funext i
  have h := ((models ..).mp hu).1 i.succ.succ
  have k := ((models ..).mp hv).1 i.succ.succ
  simp only [mix,left_in,right_out,common_in,if_true,if_false,seed,store_one,Bool.xor_false,
    Fin.cons_succ] at h k
  exact h.trans k.symm

theorem frontiers (n : ℕ) :
    2^n≤(ClauseFrontierOrder.rowFrontier (formula n true) (prefixSites n).toFinset).card ∧
    2^n≤(ClauseFrontierOrder.residualFrontier (formula n true) (prefixSites n).toFinset).card := by
  constructor
  · simpa [Bits] using ClauseFrontierOrder.certified_count _ _
      (ClauseFrontierOrder.rows_mono (formula n true) (prefixSites n).toFinset) seed seed accepted exclusive
  · simpa [Bits] using ClauseFrontierOrder.certified_count _ _
      (ClauseFrontierOrder.residual_mono (formula n true) (prefixSites n).toFinset) seed seed accepted exclusive

/-- This is the actual length after the specified sequence of operations,
including row dominance, dead-branch removal and pruning. -/
theorem executed (n : ℕ) :
    2^n≤(ClauseFrontierOrder.executed (formula n true) (prefixSites n)).length := by
  classical
  let fs := ClauseFrontierOrder.executed (formula n true) (prefixSites n)
  have found (u : Bits n) : ∃G∈fs,G.eval (seed u)=true :=
    List.any_eq_true.mp (ClauseFrontierOrder.retains _ _ (distinct n) _ _ (accepted u))
  choose out mem hit using found
  let point (u : Bits n) : ↥fs.toFinset := ⟨out u,List.mem_toFinset.mpr (mem u)⟩
  have inj : Function.Injective point := by
    intro u v eq
    have same : out u=out v := congrArg Subtype.val eq
    obtain ⟨x,h⟩ := ClauseFrontierOrder.original_branch _ _ (distinct n) _ (mem u)
    exact exclusive x u v ((h _).symm.trans (hit u)) ((h _).symm.trans (same.symm ▸ hit v))
  have size := Fintype.card_le_of_injective point inj
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe] at size
  exact size.trans (List.toFinset_card_le fs)

end PhysicalPnp.ClauseFrontierAffine.Mixed
