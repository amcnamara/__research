import PhysicalPnp.FixedSearchDotRadiusScale

/-! A ceiling for the sufficient inequalities used by the dot-product
spacer argument. This says which clocks that argument can certify. It
makes no assertion about the actual success of a code outside its range. -/
namespace PhysicalPnp.FixedSearch.DotRadius

open QuantumRawParity (Bits)
open ClockedDescription (code)

theorem clock_ceiling (a b : Bits n) (g L i u k : ℕ) (size : (DotSpacer.file g a b).length ≤ L)
    (room : 8*((u+1)*(i+5)+4)^k ≤ 2^n) (early : u+1 ≤ 2*g*(k+1)) :
    4*(u+1) ≤ L*(L+1) := by
  have gap : 8*g ≤ L := by rw [DotSpacer.size] at size; omega
  have raw := (SpectralRawFormula.parameter_bounds _ _ (DotSpacer.parsed g a b)).1
  change (List.range (DotWitness.width n)).length ≤ (DotSpacer.file g a b).length at raw
  simp only [List.length_range,DotWitness.width] at raw
  have words : n ≤ L := by omega
  have pow := Nat.pow_le_pow_left (show 2 ≤ (u+1)*(i+5)+4 by omega) k
  have klen : k ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega : 2^k ≤ 2^n)
  calc
    4*(u+1) ≤ 4*(2*g*(k+1)) := Nat.mul_le_mul_left _ early
    _ = (8*g)*(k+1) := by ring
    _ ≤ L*(L+1) := Nat.mul_le_mul gap (by omega)

/-- At each cutoff an eligible word with at most four times the bit
length of L+1 already has a clock outside the certificate inequalities
for every spacer file through L. -/
theorem certificate_ceiling (L : ℕ) :
    ∃u : ℕ,(code 0 u).length ≤ 4*(L+1).size ∧
      ∀(n g : ℕ) (a b : Bits n),(DotSpacer.file g a b).length ≤ L → ∀k : ℕ,
        ¬(8*((u+1)*(0+5)+4)^k ≤ 2^n ∧ u+1 ≤ 2*g*(k+1)) := by
  let u := (L+1)^2-1
  have pos : 0 < (L+1)^2 := by positivity
  have clock : u+1 = (L+1)^2 := by dsimp [u]; omega
  have encoded := ClockedDescription.cost 0 u (Nat.zero_le _)
  rw [clock] at encoded
  have bitLimit : L+1 ≤ 2^(L+1).size := (Nat.lt_size_self _).le
  have length : (code 0 u).length ≤ 4*(L+1).size := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    calc
      2^(code 0 u).length ≤ ((L+1)^2)^2 := encoded
      _ ≤ ((2^(L+1).size)^2)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left bitLimit 2) 2
      _ = 2^(4*(L+1).size) := by rw [←pow_mul,←pow_mul]; congr 1; ring
  refine ⟨u,length,fun n g a b short k ⟨room,early⟩ => ?_⟩
  have impossible := clock_ceiling a b g L 0 u k short room early
  rw [clock] at impossible
  nlinarith

end PhysicalPnp.FixedSearch.DotRadius
