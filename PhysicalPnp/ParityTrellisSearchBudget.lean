import PhysicalPnp.ParityTrellisSearch

/-! Exact counts of stored entries and attempted extensions across the ordered
trellis. A compatible cut contributes 2 raised to its computed cut rank.
An impossible target contributes no live entries, even at the initial cut. -/
namespace PhysicalPnp.ParityTrellisSearch

open ParityMinimum (Bits syndrome)
open ParityCutRank (Space word columnMap)
open ParityBasis (masked)

def cutRank (C : Fin t→Bits k) (d : ℕ) := ParityBasis.cutRank C (before t d) (after t d)
def liveSize (C : Fin t→Bits k) (y : Bits k) (d : ℕ) := (live C (word k y) d).card

private theorem separated (t d : ℕ) : Disjoint (before t d) (after t d) := by
  apply Finset.disjoint_left.mpr
  intro i a b
  simp only [before,after,Finset.mem_filter,Finset.mem_univ,true_and] at a b
  omega

theorem compatible (C : Fin t→Bits k) (e : Bits t) (d : ℕ) :
    columnMap (masked C (before t d)) (word t e)+columnMap (masked C (after t d)) (word t e)=
      word k (syndrome C e) := by
  rw [selection_map,selection_map,word_syndrome]
  have disj := (separated t d).mono (Finset.filter_subset (fun i=>e i) _) (Finset.filter_subset (fun i=>e i) _)
  have join : (before t d).filter (fun i=>e i) ∪ (after t d).filter (fun i=>e i)=active e := by
    ext i
    by_cases p : i.val<d
    · simp [before,after,active,p,not_le.mpr p]
    · simp [before,after,active,p,not_lt.mp p]
  simp only [vectorSum,←Finset.sum_union disj,join]

theorem feasible_card (C : Fin t→Bits k) (y : Bits k) (e : Bits t) (hit : syndrome C e=y) (d : ℕ) :
    liveSize C y d=2^(cutRank C d) := by
  apply ParityBasis.live_count
  exact ⟨word t e,word t e,by simpa only [hit] using compatible C e d⟩

theorem live_implies_feasible (C : Fin t→Bits k) (y : Bits k) (d : ℕ) (s : Space k)
    (liveHere : s∈live C (word k y) d) : ∃e,syndrome C e=y := by
  obtain ⟨⟨a,suba,part⟩,⟨b,subb,rest⟩⟩ := (live_iff C (word k y) d s).mp liveHere
  have disj := (separated t d).mono suba subb
  refine ⟨mask (a∪b),(word k).injective ?_⟩
  rw [word_syndrome,active_mask]
  change (∑i∈a∪b,word k (C i))=_
  rw [Finset.sum_union disj]
  change vectorSum C a+vectorSum C b=_
  rw [part,rest]
  abel

theorem infeasible_card (C : Fin t→Bits k) (y : Bits k) (miss : ¬∃e,syndrome C e=y) (d : ℕ) :
    liveSize C y d=0 := by
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_iff_forall_not_mem.mpr fun s h=>miss (live_implies_feasible C y d s h)

def total (f : ℕ→ℕ) (d : ℕ) := ∑i : Fin d,f i.val

private theorem total_next (f : ℕ→ℕ) (d : ℕ) : total f (d+1)=total f d+f d :=
  Fin.sum_univ_castSucc (fun i=>f i.val)

/-- Counts in the actual forward run. The attempts include successors that
are rejected by the suffix test or merged into a cheaper entry. -/
theorem counts (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (d : ℕ) (limit : d≤t) :
    let run := report C w y d
    run.entries=total (liveSize C y) (d+1) ∧ run.attempts=2*total (liveSize C y) d ∧ run.plans=d+1 := by
  induction d with
  | zero =>
    have base := layer_card C w y 0 (by omega)
    simp only [report_eq,layers] at base ⊢
    simpa [total,liveSize] using base
  | succ d ih =>
    have enough : d<t := by omega
    obtain ⟨entries,attempts,plans⟩ := ih (by omega)
    have prev := layer_card C w y d (by omega)
    have next := layer_card C w y (d+1) limit
    simp only [report_eq] at entries attempts plans prev
    simp only [report_eq,layers,dif_pos enough] at next ⊢
    change _=total (liveSize C y) (d+1+1) ∧ _=2*total (liveSize C y) (d+1) ∧ _=_
    rw [entries,next,attempts,prev,plans,total_next _ (d+1),total_next _ d]
    simp [liveSize,Nat.mul_add]

theorem exact_budget (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (e : Bits t)
    (hit : syndrome C e=y) :
    let run := report C w y t
    run.entries=(∑d : Fin (t+1),2^cutRank C d.val) ∧
      run.attempts=2*(∑d : Fin t,2^cutRank C d.val) ∧ run.plans=t+1 := by
  have h := counts C w y t le_rfl
  simpa only [total,feasible_card C y e hit] using h

theorem budget (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) :
    let run := report C w y t
    run.entries≤(∑d : Fin (t+1),2^cutRank C d.val) ∧
      run.attempts≤2*(∑d : Fin t,2^cutRank C d.val) ∧ run.plans=t+1 := by
  by_cases sat : ∃e,syndrome C e=y
  · obtain ⟨e,hit⟩ := sat
    obtain ⟨a,b,c⟩ := exact_budget C w y e hit
    exact ⟨a.le,b.le,c⟩
  · obtain ⟨a,b,c⟩ := counts C w y t le_rfl
    simp only [total,infeasible_card C y sat,Finset.sum_const_zero,Nat.mul_zero] at a b
    exact ⟨a ▸ Nat.zero_le _,b ▸ Nat.zero_le _,c⟩

/-- The suffix table for each layer has t column sites and k output rows.
This sums the measured dense pivot-work bounds for all such tables. -/
theorem preprocessing (C : Fin t→Bits k) :
    (∑d : Fin (t+1),(ParityBasis.rankReport C (after t d.val)).siteReads) ≤ (t+1)*((2*t+1)*k^2) ∧
    (∑d : Fin (t+1),(ParityBasis.rankReport C (after t d.val)).xors) ≤ (t+1)*(t*k^2) := by
  constructor
  · simpa using Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (t+1))))
      (fun d _=>(ParityBasis.rankReport_cost C (after t d.val)).1)
  · simpa using Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (t+1))))
      (fun d _=>(ParityBasis.rankReport_cost C (after t d.val)).2.1)

end PhysicalPnp.ParityTrellisSearch
