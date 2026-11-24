import PhysicalPnp.ClauseSyndromeReplicaResidue

/-! Modulo three, the square of a switch factor is a signed character times
the original factor. Translating each legal choice by the sum of its two
rails leaves three labeled options, and their fiber has ordinary nonnegative
integer cardinality. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.ColorPairs

open scoped BigOperators symmDiff
open ClauseWalsh (character parity)
open private field_spectrum from PhysicalPnp.ClauseSyndromeReplicaResidue

def offset : List (Cell r) → Signal r
  | [] => ∅
  | c::cs => (c.left ∆ c.right) ∆ offset cs

theorem factor_twice (c : Cell r) (x : Fin r → Bool) :
    (factor c x : ZMod 3)^2 =
      -(character (c.left ∆ c.right) x : ZMod 3) * (factor c x : ZMod 3) := by
  rw [ClauseWalsh.character_symmDiff]
  simp only [factor,ClauseWalsh.character]
  cases parity c.left x <;> cases parity c.right x <;> decide

theorem spin_twice (cs : List (Cell r)) (x : Fin r → Bool) :
    (spin cs x : ZMod 3)^2 = (-1:ZMod 3)^cs.length *
      (character (offset cs) x : ZMod 3) * (spin cs x : ZMod 3) := by
  induction cs with
  | nil => simp [spin,offset]
  | cons c cs ih =>
    change (((factor c x * spin cs x : ℤ) : ZMod 3))^2 = _
    rw [Int.cast_mul,mul_pow,factor_twice,ih]
    simp only [List.length_cons,pow_succ,offset,ClauseWalsh.character_symmDiff,Int.cast_mul]
    change _ = _ * (((factor c x * spin cs x : ℤ) : ZMod 3))
    rw [Int.cast_mul]
    ring

private theorem two_unit (r : ℕ) : (2:ZMod 3)^r ≠ 0 := pow_ne_zero r (by decide)

/-- All targets of a two-copy experiment are translated single-copy target
counts with one common sign in the field of three elements. -/
theorem double_shift (cs : List (Cell r)) (t : Signal r) :
    (count (copies cs 2) t : ZMod 3) = (-1:ZMod 3)^cs.length * (count cs (offset cs ∆ t) : ZMod 3) := by
  apply mul_left_cancel₀ (two_unit r)
  calc
    _ = ∑ x : Fin r → Bool, (character t x : ZMod 3)*(spin (copies cs 2) x : ZMod 3) :=
      field_spectrum 3 _ _
    _ = (-1:ZMod 3)^cs.length *
        ∑ x : Fin r → Bool, (character (offset cs ∆ t) x : ZMod 3)*(spin cs x : ZMod 3) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [copies_spin,Int.cast_pow,spin_twice,ClauseWalsh.character_symmDiff,Int.cast_mul]
      ring
    _ = _ := by rw [←field_spectrum]; ring

private theorem odd_power (z : ZMod 3) (k : ℕ) (odd : Odd k) : z^k = z := by
  obtain ⟨j,rfl⟩ := odd
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega,pow_add,ih]
    simpa only [pow_succ' z 2] using (ZMod.pow_card z)

theorem odd_copy (cs : List (Cell r)) (t : Signal r) (k : ℕ) (odd : Odd k) :
    (count (copies cs k) t : ZMod 3) = (count cs t : ZMod 3) := by
  apply mul_left_cancel₀ (two_unit r)
  rw [field_spectrum,field_spectrum]
  apply Finset.sum_congr rfl
  intro x _
  rw [copies_spin,Int.cast_pow,odd_power _ k odd]

/-- The three choices are distinct incidence labels even when their resulting
syndromes coincide. For a path on a,b,c they pick (a,c), (b,c), (a,b). -/
def selected (c : Cell r) : Choice → Signal r
  | .off => c.left ∆ c.right
  | .left => c.right
  | .right => c.left

theorem selected_eq (c : Cell r) (k : Choice) :
    selected c k = (c.left ∆ c.right) ∆ c.read k := by
  cases k <;> simp [selected,Cell.read,symmDiff_assoc,symmDiff_left_comm]

/-- XOR the two selected incidences from each position and reject a tape of
the wrong length. -/
def pairRead : List (Cell r) → List Choice → Option (Signal r)
  | [],[] => some ∅
  | c::cs,k::ks => (pairRead cs ks).map (fun s => selected c k ∆ s)
  | _,_ => none

theorem translated_read (cs : List (Cell r)) (ks : List Choice) :
    pairRead cs ks = (reading cs ks).map (fun s => offset cs ∆ s) := by
  induction cs generalizing ks with
  | nil => cases ks <;> simp [pairRead,reading,offset]
  | cons c cs ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      simp only [pairRead,reading,ih,selected_eq,offset]
      cases reading cs ks <;> simp [symmDiff_assoc,symmDiff_left_comm]

theorem pair_read_iff (cs : List (Cell r)) (ks : List Choice) (t : Signal r) :
    pairRead cs ks = some t ↔ reading cs ks = some (offset cs ∆ t) := by
  rw [translated_read]
  constructor
  · intro h
    obtain ⟨a,hit,eq⟩ := Option.map_eq_some_iff.mp h
    have back := congrArg (fun s => offset cs ∆ s) eq
    simpa using hit.trans (congrArg some (show a=offset cs ∆ t by simpa using back))
  · intro hit
    simp [hit]

/-- Number of settings, counting multiple choices with the same parity
separately. A zero target requires even incidence at every junction. -/
def pairCount (cs : List (Cell r)) (t : Signal r) := count cs (offset cs ∆ t)

theorem pair_card (cs : List (Cell r)) (t : Signal r) :
    Nat.card {ks : List Choice // pairRead cs ks=some t} = pairCount cs t :=
  (Nat.card_congr (Equiv.subtypeEquivRight (fun ks => pair_read_iff cs ks t))).trans (card cs _)

end PhysicalPnp.ClauseSyndrome.Replica.ColorPairs
