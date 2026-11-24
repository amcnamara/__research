import PhysicalPnp.QuantumRawParityPairsLayout

/-! A public table of all direct sign offsets can be built before loading
any program. The meter counts symbolic tag comparisons once the public
layout is available. The input bits and the oracle are never inspected. -/
namespace PhysicalPnp.QuantumRawParityPairs
open QuantumRawParity (Source)
open private writeFrame literal from PhysicalPnp.QuantumRawParityChain

def seek (needle : Source m) : List (Source m)→ℕ×ℕ
  | [] => (0,0)
  | a::as =>
    if a=needle then (0,1) else let p:=seek needle as; (p.1+1,p.2+1)

theorem seek_value (s : Source m) (xs : List (Source m)) : (seek s xs).1=xs.idxOf s := by
  induction xs with
  | nil => rfl
  | cons a as ih => by_cases hit : a=s <;> simp [seek,hit,ih]

theorem seek_work (s : Source m) (xs : List (Source m)) : (seek s xs).2≤xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    by_cases hit : a=s
    · simp [seek,hit]
    · simpa [seek,hit] using ih

def directory (m : ℕ) : Vector ℕ m×ℕ :=
  let xs := QuantumRawParity.layout m
  let found := Vector.ofFn (fun i : Fin m=>seek (.literal i false) xs)
  (found.map Prod.fst,∑i : Fin m,(found.get i).2)

theorem directory_data (m : ℕ) (i : Fin m) : (directory m).1.get i=(data i).val := by
  simp [directory,Vector.get,seek_value,data,offset]

theorem directory_comparisons (m : ℕ) : (directory m).2≤m*(QuantumRawParity.layout m).length := by
  have work := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin m) _=>seek_work (.literal i false) (QuantumRawParity.layout m))
  simpa [directory,Vector.get] using work

theorem framing_indices (m : ℕ) : (one m).val=0 ∧ (zero m).val=3 := by
  refine ⟨?_,rfl⟩
  simp [one,offset,QuantumRawParity.layout,QuantumRawParity.rows,writeFrame]

end PhysicalPnp.QuantumRawParityPairs
