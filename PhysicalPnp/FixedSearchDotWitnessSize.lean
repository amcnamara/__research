import PhysicalPnp.FixedSearchDotWitness

/-! Count logical sites, clause records and bits in the raw dot-product files. -/
namespace PhysicalPnp.FixedSearch.DotWitness

open QuantumRawParity (Bits)

theorem records (a b : Bits n) : LocalCNF.records (formula a b) = 24*n+5 := by
  have left (is : List (Fin n)) :
      LocalCNF.records (is.map (fun i => [(data i,a i)])) = 2*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      change 2 + LocalCNF.records (is.map _) = _
      rw [ih, List.length_cons]; omega
  have gates (is : List (Fin n)) :
      LocalCNF.records (is.flatMap (fun i => gate i (b i))) = 16*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons, LocalCNF.records_append, ih, List.length_cons]
      change 16 + _ = _
      omega
  have dirs (is : List (Fin (width n))) : LocalCNF.records (is.map Positive.taut) = 3*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      change 3 + LocalCNF.records (is.map _) = _
      rw [ih, List.length_cons]; omega
  simp only [formula, leftRows, rightRows, LocalCNF.records_append, left, gates,
    Positive.pad, List.ofFn_eq_map, dirs, List.length_finRange]
  change 2*n + (16*n + 2 + 3*(n+n+1)) = _
  omega

theorem query_records (a b : Bits n) : LocalCNF.records (pin (formula a b) 0 false) = 24*n+7 := by
  rw [records_pin, records]; omega

theorem raw_size (a b : Bits n) :
    (file a b).length ≤ 1+(2*(width n).size+3)*(24*n+5) ∧
    (query a b).length ≤ 1+(2*(width n).size+3)*(24*n+7) := by
  exact ⟨by simpa only [file, records] using HistoryCNF.serialize_length (formula a b),
    by simpa only [query, query_records] using HistoryCNF.serialize_length (pin (formula a b) 0 false)⟩

/-- A common explicit quadratic bound for the positive input and its first query. -/
theorem polynomial_size (a b : Bits n) :
    (file a b).length ≤ 1+(4*n+5)*(24*n+7) ∧ (query a b).length ≤ 1+(4*n+5)*(24*n+7) := by
  have small : (width n).size ≤ width n := Nat.size_le.mpr Nat.lt_two_pow_self
  have factor : 2*(width n).size+3 ≤ 4*n+5 := by dsimp [width] at small ⊢; omega
  exact ⟨(raw_size a b).1.trans (Nat.add_le_add_left (Nat.mul_le_mul factor (by omega)) _),
    (raw_size a b).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ factor) _)⟩

end PhysicalPnp.FixedSearch.DotWitness
