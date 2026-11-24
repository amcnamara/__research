import PhysicalPnp.DetectorPlacementSource

/-! Bounded little-endian decoding of the fair-bit tape used by the detector source.
The final tape symbol is inspected to distinguish an exact address from a strict prefix. -/
namespace PhysicalPnp.DetectorPlacement.Preparation

structure AddressRead where
  value : Option ℕ
  probes : ℕ
  work : ℕ
  deriving Repr

/-- One tape-symbol inspection per call. Forming a binary numeral by shifting and
adding a bit is charged linearly in the number of remaining address positions. -/
def readAddress : ℕ → Word → AddressRead
  | 0, [] => ⟨some 0,1,2⟩
  | 0, _::_ => ⟨none,1,2⟩
  | _+1, [] => ⟨none,1,2⟩
  | k+1, b::bs =>
    let r := readAddress k bs
    ⟨r.value.map (Nat.bit b),r.probes+1,r.work+3*k+7⟩

private theorem index_cons (f : Fin (k+1)→Bool) :
    (Transmission.wordIndex _ f).val =
      Nat.bit (f 0) (Transmission.wordIndex _ fun i : Fin k => f i.succ).val := by
  change (∑ i : Fin (k+1), (finTwoEquiv.symm (f i)).val*2^i.val) =
    Nat.bit (f 0) (∑ i : Fin k, (finTwoEquiv.symm (f i.succ)).val*2^i.val)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,←Nat.mul_assoc]
  rw [←Finset.sum_mul]
  cases h : f 0 <;> simp [finTwoEquiv,Nat.bit] <;> omega

/-- A physically supplied list of bits selects exactly the slot of the mathematical source. -/
theorem readAddress_ofFn (k : ℕ) (f : Fin k→Bool) :
    (readAddress k (List.ofFn f)).value=some (Transmission.wordIndex _ f).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ,index_cons]
    simp [readAddress,ih]

theorem readAddress_bad (k : ℕ) (xs : Word) (h : xs.length≠k) :
    (readAddress k xs).value=none := by
  induction k generalizing xs with
  | zero => cases xs <;> simp_all [readAddress]
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have hn : xs.length≠k := fun eq => h (by simp [eq])
      simp [readAddress,ih xs hn]

/-- Oversized inputs stop at the first trailing symbol. Missing bits stop at the end marker. -/
theorem address_probes (k : ℕ) (xs : Word) :
    (readAddress k xs).probes = min k xs.length+1 := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [readAddress]
  | succ k ih => cases xs <;> simp [readAddress,ih,Nat.succ_min_succ]

theorem address_work (k : ℕ) (xs : Word) :
    (readAddress k xs).work ≤ 4*(k+1)^2+2 := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [readAddress]
  | succ k ih =>
    cases xs with
    | nil => simp [readAddress]
    | cons b bs =>
      change (readAddress k bs).work+3*k+7 ≤ 4*(k+1+1)^2+2
      nlinarith only [ih bs,Nat.zero_le k]

end PhysicalPnp.DetectorPlacement.Preparation
