import PhysicalPnp.ClauseCoverSearchMeter

/-! A short-circuit trace of the public selector. Only calls of its binary
leaf contribute one. The answer matches the actual search, and the leaf
count is bounded by the existing meter along that same execution. -/
namespace PhysicalPnp.ClauseCoverSearchOrder
open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Meter)
open ClauseCoverSearch (run leaf pivot choices put)
open ClausePairBlindRestriction (restrict)
open private makeRows from PhysicalPnp.ClausePairProbeWork

def first (f : α→Meter (Option β)) : List α→Meter (Option β)
  | [] => ⟨none,0⟩
  | p::ps =>
    let tried := f p
    match tried.value with
    | some v => ⟨some v,tried.work⟩
    | none => let tail := first f ps; ⟨tail.value,tried.work+tail.work⟩

theorem first_value (f : α→Meter (Option β)) (xs : List α) :
    (first f xs).value=xs.findSome? (fun x=>(f x).value) := by
  induction xs with
  | nil => rfl
  | cons p ps ih => cases h : (f p).value <;> simp [first,h,ih]

theorem first_none (f : α→Meter (Option β)) (xs : List α) (L : ℕ)
    (rejected : ∀p∈xs,f p=⟨none,L⟩) : first f xs=⟨none,xs.length*L⟩ := by
  induction xs with
  | nil => simp [first]
  | cons p ps ih =>
    rw [List.forall_mem_cons] at rejected
    simp [first,rejected.1,ih rejected.2,Nat.succ_mul,Nat.add_comm]

def traceBranch (recurse : Formula n→Meter (Option (Vector Bool n))) (F : Formula n) (p : Fin n×Bool) :=
  let child := recurse (restrict F p.1 p.2)
  ClauseEnergyPolynomial.Meter.mk (child.value.map (fun v=>put v p.1 p.2)) child.work

def trace : ℕ → Formula n→Meter (Option (Vector Bool n))
  | 0,F => ⟨leaf F,1⟩
  | k+1,F =>
    match pivot F with
    | none => ⟨leaf F,1⟩
    | some sites => first (traceBranch (trace k) F) (choices sites)

theorem trace_value (k : ℕ) (F : Formula n) : (trace k F).value=run k F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    cases h : pivot F <;> simp [trace,run,h,first_value,traceBranch,ih]

private theorem first_le (f g : α→Meter (Option β)) (xs : List α)
    (answers : ∀p,(f p).value=(g p).value) (counted : ∀p,(f p).work≤(g p).work) :
    (first f xs).work≤(ClauseCoverSearch.firstReport g xs).work := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have one := counted p
    cases h : (g p).value <;> simp only [first,ClauseCoverSearch.firstReport,answers,h] <;> omega

private theorem leaf_work (F : Formula n) : 1≤(ClauseCoverSearch.leafReport F).work := by
  cases n with
  | zero => simp [ClauseCoverSearch.leafReport]
  | succ n =>
    cases h : (GroundReadoutBinarySolver.metered (makeRows (0 : Fin (n+1)) F).value).value <;>
      simp [ClauseCoverSearch.leafReport,h]

theorem trace_le_work (k : ℕ) (F : Formula n) : (trace k F).work≤(ClauseCoverSearch.report k F).work := by
  induction k generalizing F with
  | zero => exact leaf_work F
  | succ k ih =>
    cases found : pivot F with
    | none =>
      simp only [trace,ClauseCoverSearch.report,ClauseCoverSearch.pivot_value,found]
      omega
    | some sites =>
      have answers (p : Fin n×Bool) : (traceBranch (trace k) F p).value=
          (ClauseCoverSearch.branch (ClauseCoverSearch.report k) F p).value := by
        simp only [traceBranch,ClauseCoverSearch.branch,trace_value,ClauseCoverSearch.value,ClausePairBlindRestriction.report_value]
      have costs (p : Fin n×Bool) : (traceBranch (trace k) F p).work≤
          (ClauseCoverSearch.branch (ClauseCoverSearch.report k) F p).work := by
        simp only [traceBranch,ClauseCoverSearch.branch,ClausePairBlindRestriction.report_value]
        have child := ih (restrict F p.1 p.2)
        omega
      have all := first_le _ _ (choices sites) answers costs
      simp only [trace,ClauseCoverSearch.report,ClauseCoverSearch.pivot_value,found]
      omega

end PhysicalPnp.ClauseCoverSearchOrder
