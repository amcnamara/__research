import PhysicalPnp.ClauseQuadratic

/-! Bounds for the promise algorithm, measured in input evaluations and
materialized unit records of the integral flow. Each public energy query
reads a Boolean assignment of Hamming weight at most two. -/
namespace PhysicalPnp.ClauseQuadratic

open LocalReferenceSpin (Formula)
open ClauseQuadraticFlow (units records)

theorem support_count (n : ℕ) : (supports n).length ≤ 1+n*(n+1) := by
  let row (i : Fin n) := ({i} : Finset (Fin n)) :: (List.finRange n).map (fun j => {i,j})
  have rowLen (xs : List (Fin n)) : (xs.flatMap row).length=xs.length*(n+1) := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [List.flatMap_cons,ih,row,Nat.succ_mul,add_comm,add_assoc,add_left_comm]
  exact (List.dedup_sublist (∅ :: (List.finRange n).flatMap row)).length_le.trans
    (by rw [List.length_cons,rowLen,List.length_finRange]; omega)

/-- Signed list of actual inputs for one finite difference. Repeated queries
are charged separately, so the bound does not require caching. -/
def probes (s : Finset (Fin n)) : List (ℤ × Finset (Fin n)) :=
  match s.sort (·≤·) with
  | [] => [(1,∅)]
  | [i] => [(1,{i}),(-1,∅)]
  | [i,j] => [(1,{i,j}),(-1,{i}),(-1,{j}),(1,∅)]
  | _ => []

theorem probes_value (F : Formula n) (s : Finset (Fin n)) :
    ((probes s).map (fun q=>q.1*testEnergy F q.2)).sum = sample F s := by
  unfold probes sample
  generalize s.sort (·≤·) = l
  rcases l with _|⟨i,_|⟨j,_|⟨k,l⟩⟩⟩ <;> simp <;> ring

theorem probe_count (n : ℕ) : ((supports n).flatMap probes).length ≤ 4*(1+n*(n+1)) := by
  have each (s : Finset (Fin n)) : (probes s).length≤4 := by
    unfold probes
    split <;> simp
  have all (l : List (Finset (Fin n))) : (l.flatMap probes).length ≤ 4*l.length := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have := each s
      omega
  exact (all (supports n)).trans (Nat.mul_le_mul_left _ (support_count n))

private theorem range (F : Formula n) (s : Finset (Fin n)) :
    0≤testEnergy F s ∧ testEnergy F s≤(F.length : ℤ) :=
  ⟨Int.ofNat_nonneg _,Int.ofNat_le.mpr (List.length_filter_le _ _)⟩

private theorem abs_sub (a b : ℤ) (m : ℕ) (ha : 0≤a ∧ a≤m) (hb : 0≤b ∧ b≤m) :
    (a-b).natAbs≤m := by
  cases h : a-b with
  | ofNat k => change a-b=(k : ℤ) at h; simp; omega
  | negSucc k => simp; omega

theorem units_per_support (F : Formula n) (s : Finset (Fin n)) :
    units (lower s (sample F s))≤6*F.length := by
  unfold lower sample
  generalize s.sort (·≤·) = l
  rcases l with _|⟨i,_|⟨j,_|⟨k,l⟩⟩⟩
  · simp [units]
  ·
    change 2*(testEnergy F {i}-testEnergy F ∅).natAbs≤6*F.length
    have ab := abs_sub _ _ _ (range F {i}) (range F ∅)
    omega
  · change 3*(-(testEnergy F {i,j}-testEnergy F {i}-testEnergy F {j}+testEnergy F ∅)).toNat≤6*F.length
    have ab := range F {i,j}
    have a := range F {i}
    have b := range F {j}
    have c := range F ∅
    omega
  · simp [units]

theorem unit_bound (F : Formula n) :
    (records (items F)).length≤(1+n*(n+1))*(6*F.length) := by
  rw [ClauseQuadraticFlow.record_count]
  have all (l : List (Finset (Fin n))) :
      ((l.map (fun s=>lower s (sample F s))).map units).sum≤l.length*(6*F.length) := by
    induction l with
    | nil => simp
    | cons s l ih =>
      change units (lower s (sample F s)) + _ ≤ (l.length+1)*(6*F.length)
      rw [Nat.succ_mul]
      exact (Nat.add_le_add (units_per_support F s) ih).trans_eq (Nat.add_comm ..)
  exact (all (supports n)).trans (Nat.mul_le_mul_right _ (support_count n))

/-- The flow consumes two directed unit records per undirected record.
The counts are the actual edge-eligibility and augmentation membership probes. -/
theorem flow_probes (F : Formula n) :
    let M := 2*((1+n*(n+1))*(6*F.length))
    let out := SignedCutFlow.solve (ClauseQuadraticFlow.graph (items F))
      (SignedCutFlow.source n) (SignedCutFlow.sink n)
    out.edgeProbes+out.pathProbes ≤ (M+1)*((n+2)*M)+M*(M*M) := by
  dsimp only
  have bound : (records (items F)).length*2 ≤ 2*((1+n*(n+1))*(6*F.length)) := by
    rw [Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ (unit_bound F)
  apply (ClauseQuadraticFlow.flow_budget (items F)).trans
  gcongr

end PhysicalPnp.ClauseQuadratic
