import PhysicalPnp.FixedSearchDotPathLength
import PhysicalPnp.FixedSearchDotRadiusScale

/-! A quadratic native predictor yields a matching leading coefficient
for the length of one common clocked description on the dot family. -/
namespace PhysicalPnp.FixedSearch.DotPath

open QuantumRawParity (Bits)
open ClockedDescription (code decode)

def Predicts (M : Machine) (K : ℕ) : Prop :=
  ∀(n g : ℕ) (a b : Bits n) (i : Fin (DotWitness.width n)),let q := query g a b i
    (M.run (M.initial q []) (K*(q.length+2)^2)).control = .halt (!(DotWitness.witness a b i))

def Covers (N : ℕ) (c : Word) : Prop :=
  ∀(n g : ℕ) (a b : Bits n),(DotSpacer.file g a b).length ≤ N →
    decode c (DotSpacer.file g a b) = some (List.ofFn (DotWitness.witness a b))

private def timeout (M : Machine) (K N : ℕ) := index M + K*(2*N+2)^2

private theorem listed (M : Machine) (K N : ℕ) : index M ≤ timeout M K N := Nat.le_add_right ..

theorem cover (predicts : Predicts M K) (N : ℕ) : Covers N (code (index M) (timeout M K N)) := by
  intro n g a b fits
  rw [ClockedDescription.read_code _ _ (listed M K N),catalog_index]
  apply checked
  intro i
  let q := query g a b i
  have len : q.length ≤ 2*N := (query_length g a b i).trans (by omega)
  have onTime : K*(q.length+2)^2 ≤ timeout M K N :=
    (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right len 2) 2)).trans (Nat.le_add_left ..)
  simpa only [Program.decode_spelling] using Program.simulate_halt M q onTime (predicts n g a b i)

private theorem bits (M : Machine) (K N : ℕ) :
    (code (index M) (timeout M K N)).length ≤ 4*(N+1).size + 2*(index M+4*K+1).size := by
  let A := index M+4*K+1
  let v := N+1
  have high : timeout M K N+1 ≤ A*v^2 := by
    dsimp [A,v,timeout]
    nlinarith only [Nat.zero_le (index M*N^2),Nat.zero_le (index M*N),Nat.zero_le (N^2),Nat.zero_le N]
  have price := (ClockedDescription.cost _ _ (listed M K N)).trans (Nat.pow_le_pow_left high 2)
  have cap := Nat.mul_le_mul (Nat.lt_size_self A).le (Nat.pow_le_pow_left (Nat.lt_size_self v).le 2)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    2^(code (index M) (timeout M K N)).length ≤ (A*v^2)^2 := price
    _ ≤ (2^A.size*(2^v.size)^2)^2 := Nat.pow_le_pow_left cap 2
    _ = 2^(4*v.size+2*A.size) := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_add]
      congr 1
      ring

theorem upper (predicts : Predicts M K) :
    ∃C : ℕ,∀N : ℕ,∃c : Word,c.length ≤ 4*(N+1).size+C ∧ Covers N c :=
  ⟨2*(index M+4*K+1).size,fun N => ⟨_,bits M K N,cover predicts N⟩⟩

theorem lower (j : ℕ) (c : Word) (works : Covers (DotRadius.cutoff j) c) : 4*j+3 < c.length := by
  by_contra! short
  let ns := DotRadius.dimension j
  have amount := DotRadius.frequent j c short
  have pass (p : Bits ns × Bits ns) : (decode c (DotRadius.casesAt j p)).isSome = true := by
    rw [show decode c (DotRadius.casesAt j p) = _ from works _ _ p.1 p.2 (DotRadius.valid j p).1]
    rfl
  have empty : ClockedDescription.SharedTests.misses (DotRadius.casesAt j) c = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x _ bad
    have ok := pass x
    simp_all [Option.isSome_iff_ne_none]
  rw [empty,Finset.card_empty,Nat.mul_zero] at amount
  exact (Nat.not_lt_of_ge amount) Fintype.card_pos

end PhysicalPnp.FixedSearch.DotPath
