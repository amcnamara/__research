import PhysicalPnp.ClauseSyndromeReplicaRotation
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Nat.Prime.Basic

/-! For every odd number of replicas the cyclically fixed successful settings
are exactly the repeated original witnesses. At prime order every other
successful setting has full period. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.Rotation

open scoped symmDiff
open private combine from PhysicalPnp.ClauseSyndromeReplicaRotation

/-- The public mounting repeats complete choice tapes in the original order. -/
def clone (k : ℕ) (a : List Choice) := (List.replicate k a).flatten

theorem tally_odd (cs : List (Cell r)) (k : ℕ) (odd : Odd k) (a : List Choice) :
    tally cs (List.replicate k a) = reading cs a := by
  obtain ⟨j,rfl⟩ := odd
  induction j with
  | zero => cases v : reading cs a <;> simp [tally,combine,v]
  | succ j ih =>
    rw [show 2*(j+1)+1=(2*j+1)+1+1 by omega,List.replicate_succ,List.replicate_succ,tally,tally,ih]
    cases v : reading cs a <;> simp [combine]

/-- A successful flat tape fixed by one complete block shift is precisely a
replication of an original witness for the same target. -/
theorem fixed_iff (cs : List (Cell r)) (k : ℕ) (odd : Odd k) (t : Signal r) (ks : List Choice) :
    reading (copies cs k) ks = some t ∧ move cs ks = ks ↔
      ∃ a, reading cs a = some t ∧ ks = clone k a := by
  constructor
  · rintro ⟨success,fixed⟩
    let bs := chunks cs.length k ks
    have len : bs.length = k := chunks_length ..
    obtain ⟨ok,flat⟩ : tally cs bs = some t ∧ bs.flatten = ks := chunks_success cs k ks t success
    have rot := (tally_perm cs (bs.rotate_perm 1)).trans ok
    have back := (flatten_success cs (bs.rotate 1) t rot).2
    rw [List.length_rotate,len,flatten_turn cs bs t ok,flat,fixed] at back
    have same : bs.rotate 1 = bs := back.symm
    obtain ⟨a,all⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp same
    rw [len] at all
    refine ⟨a,?_,?_⟩
    · simpa only [all,tally_odd cs k odd] using ok
    · simpa only [all,clone] using flat.symm
  · rintro ⟨a,ok,rfl⟩
    have rep := (tally_odd cs k odd a).trans ok
    exact ⟨by simpa only [List.length_replicate,clone] using
      (flatten_success cs (List.replicate k a) t rep).1, by
      simpa only [List.rotate_replicate,clone] using (flatten_turn cs (List.replicate k a) t rep).symm⟩

abbrev Fixed (cs : List (Cell r)) (k : ℕ) (t : Signal r) :=
  {ks : List Choice // reading (copies cs k) ks=some t ∧ move cs ks=ks}

private theorem take_clone (cs : List (Cell r)) (k : ℕ) (odd : Odd k) (t : Signal r)
    (a : List Choice) (ok : reading cs a = some t) : (clone k a).take cs.length = a := by
  obtain ⟨j,rfl⟩ := odd
  simp [clone,List.replicate_succ,← valid_length cs a t ok]

/-- Extract just the first block. Replicating it back reproduces all the
individual choices of the original fixed successful tape. -/
theorem first_witness (cs : List (Cell r)) (k : ℕ) (odd : Odd k) (t : Signal r)
    (z : Fixed cs k t) :
    reading cs (z.val.take cs.length) = some t ∧ clone k (z.val.take cs.length) = z.val := by
  obtain ⟨a,ok,same⟩ := (fixed_iff cs k odd t z.val).mp z.property
  rw [same,take_clone cs k odd t a ok]
  exact ⟨ok,rfl⟩

def fixedEquiv (cs : List (Cell r)) (k : ℕ) (odd : Odd k) (t : Signal r) :
    Fixed cs k t ≃ Tape cs t where
  toFun z := ⟨z.val.take cs.length,(first_witness cs k odd t z).1⟩
  invFun z := ⟨clone k z.val,(fixed_iff cs k odd t _).mpr ⟨z.val,z.property,rfl⟩⟩
  left_inv z := Subtype.ext (first_witness cs k odd t z).2
  right_inv z := Subtype.ext (take_clone cs k odd t z.val z.property)

theorem fixed_count (cs : List (Cell r)) (k : ℕ) (odd : Odd k) (t : Signal r) :
    Nat.card (Fixed cs k t) = count cs t :=
  (Nat.card_congr (fixedEquiv cs k odd t)).trans (card cs t)

def step (cs : List (Cell r)) (k : ℕ) (t : Signal r) (z : Tape (copies cs k) t) :
    Tape (copies cs k) t := ⟨move cs z.val,move_success cs k t z.val z.property⟩

theorem step_power (cs : List (Cell r)) (k : ℕ) (t : Signal r) (n : ℕ) (z : Tape (copies cs k) t) :
    (((step cs k t)^[n]) z).val = z.val.rotate (n*cs.length) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (move cs _) = _
    rw [move,ih,List.rotate_rotate,Nat.succ_mul]

theorem period (cs : List (Cell r)) (k : ℕ) (t : Signal r) (z : Tape (copies cs k) t) :
    Function.IsPeriodicPt (step cs k t) k z := by
  apply Subtype.ext
  change (((step cs k t)^[k]) z).val = z.val
  rw [step_power,← copies_length,← valid_length _ z.val t z.property,List.rotate_length]

def shiftPerm (cs : List (Cell r)) (k : ℕ) (positive : 0 < k) (t : Signal r) :
    Equiv.Perm (Tape (copies cs k) t) where
  toFun := step cs k t
  invFun := (step cs k t)^[k-1]
  left_inv z := by
    rw [← Function.iterate_succ_apply,show (k-1).succ = k by omega]
    exact period cs k t z
  right_inv z := by
    rw [← Function.iterate_succ_apply' (step cs k t) (k-1) z,show (k-1).succ = k by omega]
    exact period cs k t z

theorem prime_period (cs : List (Cell r)) (p : ℕ) (prime : Nat.Prime p) (t : Signal r)
    (z : Tape (copies cs p) t) (notFixed : move cs z.val ≠ z.val) :
    Function.minimalPeriod (step cs p t) z = p := by
  apply ((Nat.dvd_prime prime).mp (period cs p t z).minimalPeriod_dvd).resolve_left
  intro one
  exact notFixed (congrArg Subtype.val (Function.minimalPeriod_eq_one_iff_isFixedPt.mp one))

end PhysicalPnp.ClauseSyndrome.Replica.Rotation
