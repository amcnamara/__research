import PhysicalPnp.ClauseWalshStarOrderCuts
import PhysicalPnp.ParityTrellisSearch

/-! Apply the ordering estimates to the sparse minimum-weight decoder's own
materialized rows and counters. Plans for suffix tests carry separate work.
A direct serial membership test is included for the grouped input order. -/

namespace PhysicalPnp.ClauseWalshStarOrder

open ParityCutRank (word)
open ParityTrellisSearch (report)

theorem bank_width (b : ℕ) (w : Fin (2*b+1)→ℕ) (y : Fin b→Bool) (d : ℕ) (limit : d≤2*b+1) :
    (report (columns b .grouped) w y d).rows.length≤4 := by
  rw [ParityTrellisSearch.layer_card _ _ _ _ limit]
  exact grouped_count d (word b y)

theorem grouped_bank_peak (b : ℕ) (two : 2≤b) (w : Fin (2*b+1)→ℕ) (y : Fin b→Bool) :
    (report (columns b .grouped) w y 2).rows.length=4 := by
  rw [ParityTrellisSearch.layer_card _ _ _ _ (by omega)]
  exact grouped_peak b two (word b y)

theorem separated_bank (b : ℕ) (w : Fin (2*b+1)→ℕ) (y : Fin b→Bool) :
    (report (columns b .separated) w y (b+1)).rows.length=2^b := by
  rw [ParityTrellisSearch.layer_card _ _ _ _ (by omega)]
  exact separated_count b (word b y)

/-- Actual cumulative entries, predecessor attempts, and suffix plans on
the grouped input. No assumption about costs or feasibility is required. -/
theorem grouped_counters (b : ℕ) (w : Fin (2*b+1)→ℕ) (y : Fin b→Bool) :
    let r := report (columns b .grouped) w y (2*b+1)
    r.entries≤4*(2*b+2) ∧ r.attempts≤8*(2*b+1) ∧ r.plans=2*b+2 := by
  let r (d : ℕ) := report (columns b .grouped) w y d
  have at_cut (d : ℕ) (limit : d≤2*b+1) :
      (r d).entries≤4*(d+1) ∧ (r d).attempts≤8*d ∧ (r d).plans=d+1 := by
    induction d with
    | zero =>
      have cap := bank_width b w y 0 (by omega)
      simpa only [r,ParityTrellisSearch.report_eq,ParityTrellisSearch.layers,Nat.mul_zero,Nat.zero_add,
        Nat.mul_one,le_refl,true_and,and_true] using cap
    | succ d ih =>
      have valid : d<2*b+1 := by omega
      have previous := ih valid.le
      have old := bank_width b w y d valid.le
      have new := bank_width b w y (d+1) limit
      change (r d).rows.length≤4 at old
      change (r (d+1)).rows.length≤4 at new
      have advances : (r (d+1)).entries=(r d).entries+(r (d+1)).rows.length ∧
          (r (d+1)).attempts=(r d).attempts+2*(r d).rows.length ∧ (r (d+1)).plans=(r d).plans+1 := by
        simp [r,ParityTrellisSearch.report_eq,ParityTrellisSearch.layers,valid]
      omega
  exact at_cut (2*b+1) le_rfl

structure Scan where
  accept : Bool
  dataReads : ℕ
  targetReads : ℕ
  deriving Repr

/-- Read the paired input in order, stopping as soon as a local parity fails.
The hub value is read once by the caller. -/
def armScan (h : Bool) (x : Fin (2*b+1)→Bool) (y : Fin b→Bool) : List (Fin b)→Scan
  | [] => ⟨true,0,0⟩
  | i::is =>
    let pending := h ^^ x (slot .grouped (some (i,false)))
    if (pending ^^ x (slot .grouped (some (i,true))))==y i then
      let rest := armScan h x y is
      ⟨rest.accept,rest.dataReads+2,rest.targetReads+1⟩
    else ⟨false,2,1⟩

def scan (b : ℕ) (x : Fin (2*b+1)→Bool) (y : Fin b→Bool) : Scan :=
  let h := x (slot .grouped none)
  let r := armScan h x y (List.finRange b)
  {r with dataReads := r.dataReads+1}

private theorem arm_scan (h : Bool) (x : Fin (2*b+1)→Bool) (y : Fin b→Bool) (is : List (Fin b)) :
    ((armScan h x y is).accept=true ↔
      ∀ i∈is,(h ^^ x (slot .grouped (some (i,false))) ^^ x (slot .grouped (some (i,true))))=y i) ∧
    (armScan h x y is).dataReads≤2*is.length ∧ (armScan h x y is).targetReads ≤ is.length := by
  induction is with
  | nil => simp [armScan]
  | cons i is ih =>
    by_cases pass : (h ^^ x (slot .grouped (some (i,false))) ^^ x (slot .grouped (some (i,true))))=y i
    · simp only [armScan,pass,beq_self_eq_true,if_true,List.forall_mem_cons,true_and,ih.1,List.length_cons]
      omega
    · have failed := Bool.eq_false_iff.mpr (fun ok=>pass (beq_iff_eq.mp ok))
      simp only [armScan,failed,Bool.false_eq_true,if_false,List.forall_mem_cons,pass,false_and,iff_self,
        true_and,List.length_cons]
      omega

theorem scan_exact (b : ℕ) (x : Fin (2*b+1)→Bool) (y : Fin b→Bool) :
    ((scan b x y).accept=true ↔ ParityMinimum.syndrome (columns b .grouped) x=y) ∧
      (scan b x y).dataReads≤2*b+1 ∧ (scan b x y).targetReads≤b := by
  have r := arm_scan (x (slot .grouped none)) x y (List.finRange b)
  simp only [List.mem_finRange,forall_const,List.length_finRange] at r
  refine ⟨?_,Nat.add_le_add_right r.2.1 1,r.2.2⟩
  simpa only [scan,funext_iff,check_word] using r.1

end PhysicalPnp.ClauseWalshStarOrder
