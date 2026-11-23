import PhysicalPnp.ClauseWalshStar
import PhysicalPnp.ParityBasis
import PhysicalPnp.ParityMinimumCore
import PhysicalPnp.EqualityChainCut

/-! The raw star has a linear number of independent syndrome checks and a
linear minimum weighted repair cost. A single wrong parity of weight b
suffices, separating that weighted parameter from the Hamming count. -/

namespace PhysicalPnp.ClauseWalshStar

open ClauseWalsh (Term Terms character parity preferred table)
open ClauseParityEnergy (moving supports baseline loss weights errors)

def rows (b : ℕ) := supports (moving (table (formula b)))

private theorem moving_template (b : ℕ) : moving (template b)=({hub b},(b:ℤ))::unitRecords (keys b) := by
  have ok : ∀ t∈unitRecords (keys b),(t.1 != ∅)=true := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact bne_iff_ne.mpr (key_nonempty _ hs)
  simp [moving,template,List.filter_eq_self.mpr ok]

theorem rows_perm (b : ℕ) (nonempty : 0<b) : (rows b).Perm ({hub b}::keys b) := by
  have h := ((table_perm b nonempty).filter (fun t=>t.1 != ∅)).map Prod.fst
  change (rows b).Perm (supports (moving (template b))) at h
  rw [moving_template] at h
  simpa [supports,unitRecords,List.map_map,Function.comp_def] using h

theorem row_count (b : ℕ) (nonempty : 0<b) : (rows b).length=2*b+1 := by
  rw [(rows_perm b nonempty).length_eq]
  simp [keys,leaves,pairs, Nat.two_mul]

theorem all_sites (b : ℕ) (nonempty : 0<b) (i : Fin (b+1)) : {i}∈rows b := by
  apply (rows_perm b nonempty).mem_iff.mpr
  refine Fin.cases ?_ (fun k=>?_) i
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ ((key_kind _).mpr (.inl ⟨k,rfl⟩))

theorem rank_and_checks (b : ℕ) (nonempty : 0<b) :
    (ParityBasis.compile (rows b)).rank=b+1 ∧ (ParityBasis.compile (rows b)).checks=b := by
  have rank := ParityBasis.rank_eq_of_singletons _ (all_sites b nonempty)
  refine ⟨rank,?_⟩
  rw [ParityBasis.checks_eq,rank,row_count b nonempty]
  omega

/-- These are the actual dense dynamic program's cells and predecessor
reads. They do not count the separate coefficient compiler or row reduction. -/
theorem syndrome_work (b : ℕ) (nonempty : 0<b) :
    let P := ParityBasis.compile (rows b)
    let bank := ParityMinimum.build P.checks (rows b).length P.columns (weights (moving (table (formula b))))
    bank.entries=(2*b+2)*2^b ∧ bank.transitions=2*(2*b+1)*2^b := by
  let P := ParityBasis.compile (rows b)
  have counts := ParityMinimum.counts P.columns (weights (moving (table (formula b))))
  exact ⟨counts.1.trans (by rw [(rank_and_checks b nonempty).2,row_count b nonempty]),
    counts.2.trans (by rw [(rank_and_checks b nonempty).2,row_count b nonempty])⟩

private def contribution (p : Term n) : ℤ := if p.1=∅ then p.2 else -|p.2|

private theorem baseline_sum (ts : Terms n) : baseline ts=(ts.map contribution).sum := by
  induction ts with
  | nil => rfl
  | cons p ts ih => simp [baseline,contribution,ih]

private theorem regular_baseline (ss : List (Finset (Fin n))) (h : ∀ s∈ss,s≠∅) :
    baseline (unitRecords ss) = -(ss.length:ℤ) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change (if s=∅ then (1:ℤ) else -|1|)+baseline (unitRecords ss)=_
    rw [if_neg (h s List.mem_cons_self),ih (fun t ht=>h t (List.mem_cons_of_mem _ ht))]
    simp

theorem baseline_exact (b : ℕ) (nonempty : 0<b) : baseline (table (formula b))= -2*(b:ℤ) := by
  rw [baseline_sum,((table_perm b nonempty).map contribution).sum_eq,←baseline_sum]
  change (if (∅ : Finset (Fin (b+1)))=∅ then (b:ℤ) else -|(b:ℤ)|)+
    ((if {hub b}=∅ then (b:ℤ) else -|(b:ℤ)|)+baseline (unitRecords (keys b)))=_
  rw [regular_baseline _ (key_nonempty (b:=b))]
  simp [keys,leaves,pairs,abs_of_nonneg (Nat.cast_nonneg b : 0≤(b:ℤ))]
  ring

theorem zero_budget (b : ℕ) (nonempty : 0<b) : (-baseline (table (formula b))).toNat/2=b := by
  rw [baseline_exact b nonempty]
  omega

theorem loss_exact (b : ℕ) (nonempty : 0<b) (x : Fin (b+1)→Bool) :
    loss (weights (moving (table (formula b)))) (errors (moving (table (formula b))) x)=
      b+2*EqualityChainCut.violations (formula b) x := by
  have e := ClauseParityEnergy.scaled_cost (formula b) x
  rw [scale b nonempty,baseline_exact b nonempty] at e
  omega

def shortcut (b : ℕ) (i : Fin (b+1)) := decide (i≠hub b)

theorem shortcut_model (b : ℕ) : (formula b).eval (shortcut b)=true :=
  (sat_iff b _).mpr (.inr (fun i=>by simp [shortcut,hub,Fin.succ_ne_zero]))

theorem minimum_loss (b : ℕ) (nonempty : 0<b) :
    (∀ x, b≤loss (weights (moving (table (formula b)))) (errors (moving (table (formula b))) x)) ∧
      loss (weights (moving (table (formula b)))) (errors (moving (table (formula b))) (shortcut b))=b := by
  refine ⟨fun x=>by rw [loss_exact b nonempty x]; omega,?_⟩
  rw [loss_exact b nonempty,(EqualityChainCut.zero_violations ..).mpr (shortcut_model b)]
  omega

private theorem arm_correct (b : ℕ) (s : Finset (Fin (b+1))) (mem : s∈keys b) :
    parity s (shortcut b)=true := by
  rcases (key_kind s).mp mem with ⟨i,rfl⟩|⟨i,rfl⟩
  · simp [shortcut,hub,Fin.succ_ne_zero]
  · simp [pair_parity,shortcut,hub,Fin.succ_ne_zero]

/-- The entire list of wrong nonconstant records is a singleton, including
the actual collected order and the hub record's integer weight. -/
theorem one_error (b : ℕ) (nonempty : 0<b) :
    (moving (table (formula b))).filter (fun t=>parity t.1 (shortcut b) ^^ preferred t.2)=
      [({hub b},(b:ℤ))] := by
  let bad := fun t : Term (b+1)=>parity t.1 (shortcut b) ^^ preferred t.2
  have rest : (unitRecords (keys b)).filter bad=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    simp [bad,arm_correct b s hs,preferred]
  have h := ((table_perm b nonempty).filter (fun t=>t.1 != ∅)).filter bad
  change ((moving (table (formula b))).filter bad).Perm ((moving (template b)).filter bad) at h
  rw [moving_template,List.filter_cons,rest] at h
  have head : bad ({hub b},(b:ℤ))=true := by simp [bad,shortcut,preferred,nonempty]
  simpa only [head,ite_true,List.perm_singleton] using h

end PhysicalPnp.ClauseWalshStar
