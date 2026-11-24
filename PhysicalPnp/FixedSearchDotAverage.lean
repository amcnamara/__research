import PhysicalPnp.FixedSearchDotDelay

/-! A consequence for ordinary SAT decision on the actual, singly pinned
questions. Every fixed linear-time single-head decider makes errors on a
positive fraction, even when all the tested questions have the same length. -/
namespace PhysicalPnp.FixedSearch.DotSpacer

open QuantumRawParity (Bits)

theorem decision (g : ℕ) (a b : Bits n) : HistoryCNF.binarySATLanguage (query g a b) = DotWitness.dot a b := by
  apply Bool.eq_iff_iff.mpr
  rw [query,HistoryCNF.binarySATLanguage_correct,HistoryCNF.serialize_sat_iff]
  simp only [pin_eval,forced]
  constructor
  · rintro ⟨z,head,rfl⟩
    simpa only [DotWitness.witness_zero,Bool.not_eq_false'] using head
  · intro yes
    exact ⟨_,by rw [DotWitness.witness_zero,yes]; rfl,rfl⟩

def baseLength (n : ℕ) := (DotWitness.file (fun _ : Fin n => false) (fun _ => false)).length

theorem base_eq (a b : Bits n) : (DotWitness.file a b).length = baseLength n := by
  simp only [baseLength,DotWitness.file_split,List.length_append]
  rw [DotWitness.filePrefix_length a (fun _ => false),DotWitness.suffix_length b (fun _ => false)]

theorem query_length (g : ℕ) (a b : Bits n) : (query g a b).length = 5+8*g+baseLength n := by
  rw [spelling,DotWitness.pin_spelling,←base_eq a b,DotWitness.file_split]
  simp only [List.length_append,gap_length]
  change 5+_+_+_ = _
  omega

def wrong (g n : ℕ) (out : Bits n → Bits n → Bool) :=
  Finset.univ.filter (fun p : Bits n × Bits n => out p.1 p.2 ≠ HistoryCNF.binarySATLanguage (query g p.1 p.2))

theorem linear_errors (M : Machine) (C lower : ℕ) :
    ∃n ≥ lower,∃g L,(∀a b : Bits n,(query g a b).length = L) ∧
      ∀(time : Bits n → Bits n → ℕ) (out : Bits n → Bits n → Bool),
        (∀a b,(M.run (M.initial (query g a b) []) (time a b)).control = .halt (out a b)) →
        (∀a b,time a b ≤ C*L) → 2^(2*n) ≤ 8*(wrong g n out).card := by
  let k := 8*C+1
  let A := Crossing.alphabet M
  let n := A.size*k+3+lower
  let g := baseLength n
  let L := 5+8*g+g
  have room : 8*A^k ≤ 2^n := calc
    _ ≤ 8*(2^A.size)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_size_self A).le k)
    _ = 2^(A.size*k+3) := by
      conv_rhs => rw [pow_add,pow_mul]
      omega
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  refine ⟨n,Nat.le_add_left ..,g,L,query_length g,fun time out halts cheap => ?_⟩
  have pos : 0<g := by simp [g,baseLength,DotWitness.file,Positive.encode]
  have sep (j : ℤ) (mem : j ∈ cuts n g) : DotCrossing.Separated M j (query (n:=n) g) :=
    DotCrossing.separated_of_layout M j _ (positive mem)
      (fun a b b' => before a b b' j mem) (fun a a' b => after a a' b j mem)
  have total := DotCrossing.sum_cuts M (cuts n g) (query g) sep time out halts k room
  rw [count] at total
  let P := 2^(2*n)
  let E := (DotCrossing.errors out).card
  have pop : Fintype.card (Bits n × Bits n) = P := by simp [P,Bits,Fintype.card_fun,two_mul,pow_add]
  have cap1 : L ≤ 14*g := by dsimp [L]; omega
  have cap2 : C*L ≤ 2*g*(k+1) := by
    have cap := Nat.mul_le_mul_left C cap1
    dsimp [k]
    nlinarith only [cap,Nat.zero_le (C*g)]
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Bits n × Bits n)))
    (fun p _ => (cheap p.1 p.2).trans cap2)
  simp only [Finset.sum_const,Finset.card_univ,pop,smul_eq_mul] at sum
  have bound : (4*g*(k+1))*P ≤ (4*g*(k+1))*(8*E) := by
    dsimp only [P,E] at *
    nlinarith only [total,sum]
  have eighth := Nat.le_of_mul_le_mul_left bound (by positivity)
  simpa only [wrong,decision] using eighth

end PhysicalPnp.FixedSearch.DotSpacer
