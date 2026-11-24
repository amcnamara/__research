import PhysicalPnp.OracleEffective

/-! Pricing bounded verifier simulations while computing a bit of the
separating memory. The clock sum does not charge constructing tables,
interpreting a transition, searching lists, or comparing numerical bounds. -/
namespace PhysicalPnp.OracleEffective

open OraclePhysical

/-- The finite list admits only trial lengths up to the requested one. -/
def available (i : ℕ) (p : Prefix) (wanted : ℕ) : Bool :=
  (List.range (wanted-p.limit)).any fun k =>
    let n := p.limit+1+k
    Catalog.ticks (Catalog.entry i).2.2 n < 2^n

open private offset_exists from PhysicalPnp.OracleEffectiveStage

theorem available_iff (i : ℕ) (p : Prefix) (wanted : ℕ) :
    available i p wanted ↔ inputLength i p ≤ wanted := by
  simp only [available,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  let escape := offset_exists (Catalog.entry i).2.2 p.limit
  change (∃ k < wanted-p.limit, Catalog.ticks _ (p.limit+1+k) < 2^(p.limit+1+k)) ↔
    p.limit+1+Nat.find escape ≤ wanted
  constructor
  · rintro ⟨k,within,fast⟩
    have earliest := Nat.find_min' escape fast
    omega
  · intro short
    exact ⟨_,by omega,Nat.find_spec escape⟩

/-- Return a membership bit and the sum of the deadlines for the native
tables challenged. A challenge beyond the requested length is skipped. -/
def metered (B : ℕ) (marks : List Word) (word : Word) : ℕ → ℕ → Prefix → Bool × ℕ
  | 0,_,p => (p.read word,0)
  | fuel+1,j,p =>
    if word.length ≤ p.limit then (p.read word,0) else
      let i := (Nat.unpair j).1
      if available i p word.length then
        let (value,cost) := metered B marks word fuel (j+1) (stage B marks i p)
        (value,cost+Catalog.ticks (Catalog.entry i).2.2 (inputLength i p))
      else (false,0)

private theorem agrees (B : ℕ) (marks : List Word) (w : Word) (fuel j : ℕ) (long : w.length ≤ j+fuel) :
    (metered B marks w fuel j (stages B marks j)).1 = limitRead (stages B marks) w := by
  let s := stages B marks
  have indexBound := stage_number_le _ (grows B marks) j
  induction fuel generalizing j with
  | zero => exact (frozen B marks j w ((by simpa using long : w.length ≤ j).trans indexBound)).symm
  | succ fuel ih =>
    let i := (Nat.unpair j).1
    by_cases short : w.length ≤ (s j).limit
    · rw [metered,if_pos short]; exact (frozen B marks j w short).symm
    · rw [metered,if_neg short]
      by_cases h : available i (s j) w.length
      · rw [if_pos h]
        exact ih (j+1) (by omega) (stage_number_le _ (grows B marks) _)
      · rw [if_neg h]
        have before : w.length < inputLength i (s j) := lt_of_not_ge (fun le => h ((available_iff ..).mpr le))
        have cover := (stage_spec B marks i (s j)).2.1
        have kept := frozen B marks (j+1) w (before.le.trans cover)
        rw [kept]
        change false = (stage B marks i (s j)).read w
        simp [stage,extendAt,Prefix.read,before.ne,short]

/-- The clock allocations telescope across distinct increasing input lengths.
A skipped length contributes no clock allocation. -/
theorem budget (B : ℕ) (marks : List Word) (w : Word) (fuel j : ℕ) (p : Prefix) :
    (metered B marks w fuel j p).2 + 2^(min p.limit w.length+1) ≤ 2^(w.length+1) := by
  have baseline (q : Prefix) : 2^(min q.limit w.length+1) ≤ 2^(w.length+1) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (min_le_right ..))
  induction fuel generalizing p j with
  | zero => simpa [metered] using baseline p
  | succ fuel ih =>
    rw [metered]
    split
    · simpa using baseline p
    · let i := (Nat.unpair j).1
      dsimp only
      split
      · rename_i found
        let k := inputLength i p
        let next := stage B marks i p
        have inside := (available_iff i p w.length).mp found
        have span := stage_spec B marks i p
        have low : min p.limit w.length+1 ≤ k := (Nat.succ_le_succ (min_le_left ..)).trans span.1
        have high : k ≤ min next.limit w.length := le_min span.2.1 inside
        have left : 2^(min p.limit w.length+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) low
        have right : 2^k*2 ≤ 2^(min next.limit w.length+1) := calc
          2^k*2 = 2^(k+1) := (pow_succ ..).symm
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ high)
        have ticks : Catalog.ticks (Catalog.entry i).2.2 k < 2^k :=
          (lengthAt_spec (Catalog.entry i).2.2 p.limit).2
        have future := ih (j+1) next
        change (metered B marks w fuel (j+1) next).2 + Catalog.ticks (Catalog.entry i).2.2 k +
          2^(min p.limit w.length+1) ≤ 2^(w.length+1)
        omega
      · simpa using baseline p

def measuredBit (B : ℕ) (marks : List Word) (w : Word) : Bool × ℕ :=
  if w.length≤B then (marks.contains w,0) else metered B marks w w.length 0 (stages B marks 0)

theorem bit_cost (B : ℕ) (marks : List Word) (w : Word) :
    (measuredBit B marks w).1 = effective B marks w ∧
    (measuredBit B marks w).2 + 2^(min B w.length+1) ≤ 2^(w.length+1) := by
  by_cases short : w.length≤B
  · simp [measuredBit,short,prefix_read B marks w short,min_eq_right short]
  · simp only [measuredBit,if_neg short,effective,overlay,tail_eq]
    exact ⟨agrees B marks w w.length 0 (by simp),budget ..⟩

end PhysicalPnp.OracleEffective
