import PhysicalPnp.TourSwitchTranslationExceptional

/-! A reachable candidate creates one concrete successor array and runs the
existing metered orbit checker on it. The two dense exceptional tables are
supplied; their generation or validation is outside this indexed ledger. -/
namespace PhysicalPnp.TourSwitchTranslationExceptional

open TourSwitchTranslation (Bank Layer)
open TourSwitchMerge (Table)

def orbitBudget (lanes : ℕ) := (2*lanes+3)*lanes+lanes+3+14*lanes+9

theorem trial_tests (ts : Tables s) (B : Bank s) (q : Ticket s) :
    (trial ts B q).tests = if (B.get q.2).isSome then 1 else 0 := by
  cases h : B.get q.2 <;> simp [trial,h]

theorem trial_work (ts : Tables s) (B : Bank s) (q : Ticket s) :
    (trial ts B q).work ≤ orbitBudget (s+1) := by
  cases h : B.get q.2 with
  | none =>
    rw [trial,h]
    change 5 ≤ _
    unfold orbitBudget; omega
  | some fs =>
    rw [trial,h]
    exact Nat.add_le_add_right (Nat.add_le_add_right (TourSwitchMerge.check_work _) _) _

theorem scan_tests (ts : Tables s) (B : Bank s) (qs : List (Ticket s)) :
    (scan ts B qs).tests ≤ qs.countP (fun q => (B.get q.2).isSome) := by
  induction qs with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    rw [List.countP_cons]
    unfold scan
    dsimp only
    cases h : (trial ts B q).value with
    | none =>
      change (trial ts B q).tests+(scan ts B qs).tests ≤ _
      rw [trial_tests]
      split <;> omega
    | some _ =>
      change (trial ts B q).tests ≤ _
      rw [trial_tests]
      split <;> omega

theorem scan_work (ts : Tables s) (B : Bank s) (qs : List (Ticket s)) :
    (scan ts B qs).work ≤ (qs.length+1)*(orbitBudget (s+1)+4) := by
  induction qs with
  | nil => change 1≤(0+1)*(orbitBudget (s+1)+4); omega
  | cons q qs ih =>
    have one := trial_work ts B q
    unfold scan
    dsimp only
    cases h : (trial ts B q).value with
    | none =>
      change (trial ts B q).work+(scan ts B qs).work+4 ≤ (qs.length+1+1)*(orbitBudget (s+1)+4)
      rw [Nat.succ_mul]
      omega
    | some _ =>
      change (trial ts B q).work+3 ≤ (qs.length+1+1)*(orbitBudget (s+1)+4)
      rw [Nat.succ_mul]
      omega

/-- At most two orbit tests per lane. Unreachable residues cost no orbit
test even when every offered candidate fails. -/
theorem tests (ts : Bool→Table (s+1)) (cs : List (Layer s)) : (report ts cs).tests ≤ 2*(s+1) := by
  change (scan (ts false,ts true) (TourSwitchTranslation.tableReport cs).value (tickets s)).tests ≤ _
  exact (scan_tests ..).trans ((List.countP_le_length ..).trans (ticket_count s).le)

def budget (lanes layers : ℕ) :=
  42*lanes*(layers+1)+(2*lanes+1)*(orbitBudget lanes+4)+10*lanes+9

theorem work (ts : Bool→Table (s+1)) (cs : List (Layer s)) : (report ts cs).work ≤ budget (s+1) cs.length := by
  have scanPrice := scan_work (ts false,ts true) (TourSwitchTranslation.tableReport cs).value (tickets s)
  rw [ticket_count] at scanPrice
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (TourSwitchTranslation.tableReport_work cs) scanPrice) _) _

theorem cubic (ts : Bool→Table (s+1)) (cs : List (Layer s)) :
    (report ts cs).work ≤ 42*(s+1)*(cs.length+1)+150*(s+2)^3 := by
  apply (work ts cs).trans
  unfold budget orbitBudget
  nlinarith [Nat.zero_le (s^2),Nat.zero_le (s^3)]

end PhysicalPnp.TourSwitchTranslationExceptional
