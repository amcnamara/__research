import RobustCenteredOldSum

/-! The actual row count, positive normalization and two-sided registered midpoint. -/
namespace RobustLift.Positive
open RobustLift
set_option maxRecDepth 16384
set_option exponentiation.threshold 512

private theorem block_length (xs : List α) (f : α → List β) (k : Nat) (len : ∀ x,(f x).length=k) :
    (xs.flatMap f).length=k*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [len,ih,Nat.mul_succ,Nat.add_comm]

private theorem all_positive (c : Clause) :
    2+3*failed (fun _ => false) c≤clauseGateCount c := by
  cases a : c.1.negative <;> cases b : c.2.1.negative <;> cases d : c.2.2.negative <;>
    simp [failed,failedLit,clauseGateCount,a,b,d]

theorem numbered_interval_sizes (F : Formula n) (c : Colors n) (x0 : Nat → Bool)
    (minimum : ∀ x, oldLoss F x0≤oldLoss F x) :
    let v := oldLoss F x0
    let g := (gates F).length
    let s := (rows F c).length
    2*n+3*v≤g ∧ 4240*g≤s ∧ (cleanRows F c).length≤s := by
  have zero := total_le (List.finRange n) (fun i => 2+3*failed (fun _ => false) (F i))
    (fun i => clauseGateCount (F i)) (fun i _ => all_positive (F i))
  rw [total_add,total_const,total_mul,List.length_finRange,printed_gate_total] at zero
  have min0 := minimum (fun _ => false)
  change _≤total (fun i => failed (fun _ => false) (F i)) (List.finRange n) at min0
  have placedCount := subset_total (fun _ => 1) ((occurrences F).map (placed F)) (hubs F)
    (placements_distinct F) (by
      intro h hh; obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hh; exact placed_mem F o ho)
  simp only [total_const,Nat.one_mul,List.length_map] at placedCount
  have occ : (occurrences F).length=6*(gates F).length :=
    block_length _ _ _ (fun g => by simp)
  have count := printed_length F c
  have clean : (cleanRows F c).length=480*(gates F).length+624*(hubs F).length := by
    rw [cleanRows,List.length_append]
    congr 1
    · apply block_length; intro g
      exact block_length (List.finRange 6) _ 80 (fun m => by rfl)
    · apply block_length; intro h; rfl
  dsimp only
  exact ⟨by omega,by omega,by omega⟩

private theorem numbered_atom_positive (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (w : Raw) :
    0<Native.numberedMass F c d w := by
  have positive : 0<Native.bad (Native.activityTable d) ∧ 0<Native.good (Native.activityTable d) := by
    cases d <;> decide
  rw [Native.numberedMass,Native.numbered_anchor_eq,Native.numbered_anchor_eq]
  change 0<Native.nativeMass F c d w
  rw [Native.native_mass]
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos positive.1) (Nat.pow_pos positive.2))

/-- Integer endpoints bound the full thermal row score, with positive denominator and
half-width strictly below the literal target tolerance for each nonempty formula. -/
theorem numbered_minimum_interval (gap : MGGGap) (F : Formula n) (c : Colors n) (d : FiveRow.Printer)
    (x0 : Nat → Bool) (hn : 0<n) (minimum : ∀ x, oldLoss F x0≤oldLoss F x) :
    let v := oldLoss F x0
    let h := 4*(gates F).length+2*v
    let s := (rows F c).length
    let mass := Native.numberedMass F c d
    let z := total (fun xs => mass (unpack xs)) (cube (width F c))
    let e := Native.weightedLoss F c mass
    0<s ∧ 0<z ∧ h*z≤e ∧
      (1491*2^125)*e≤((1491*h+6*n+8*v)*2^125+1491*s)*z ∧
      2^22*((3*n+4*v)*2^126+1491*s)<1491*s*2^126 := by
  let v := oldLoss F x0
  let h := 4*(gates F).length+2*v
  let s := (rows F c).length
  let mass := Native.numberedMass F c d
  let space := cube (width F c)
  let z := total (fun xs => mass (unpack xs)) space
  let e := Native.weightedLoss F c mass
  obtain ⟨gatesNeeded,large,clean⟩ := numbered_interval_sizes F c x0 minimum
  have sp : 0<s := by change 0<(rows F c).length; omega
  have positivity := total_le space (fun _ => 1) (fun xs => mass (unpack xs))
    (fun xs _ => numbered_atom_positive F c d (unpack xs))
  rw [total_const,Nat.one_mul] at positivity
  have size : space.length=2^(width F c) := cube_length _
  have lower : h*z≤e := by
    change h*total _ space≤total _ space
    rw [←total_mul]
    apply total_le; intro xs _
    have point := decoder_additive gap F c (unpack xs)
    have best := minimum (dec F c (unpack xs))
    have floor : h≤H F c (unpack xs) := by unfold h v; omega
    calc
      _ = mass (unpack xs)*h := Nat.mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_left _ floor
  refine ⟨sp,Nat.lt_of_lt_of_le (size ▸ Nat.pow_pos (by decide)) positivity,lower,?_,
    registered_midpoint n v _ s sp large gatesNeeded⟩
  have upper := numbered_mean_of_original_minimum gap F c d x0 hn minimum
  exact Nat.le_trans upper (Nat.mul_le_mul_right z (Nat.add_le_add_left
    (by rw [Nat.mul_comm 1491 s]; exact Nat.mul_le_mul_right 1491 clean) _))

end RobustLift.Positive
