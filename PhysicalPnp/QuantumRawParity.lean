import PhysicalPnp.QuantumRawParityQuery
import PhysicalPnp.QuantumRawParityMachine

/-! A bounded-error lower bound for actual bits of ordinary binary SAT
files. The common public length may be used in preparing the initial state,
between queries, and at readout. The arbitrary complex work space includes
ancillas; only the addressed file bit may depend on the hidden signs. -/
namespace PhysicalPnp.QuantumRawParity
open QuantumSearchHybrid (State Reader)
open QuantumSearchDecision (Measurement probability)
open ClauseOverlapLadder (total)
noncomputable section

abbrev Address (m : ℕ) := Fin (layout m).length

def rawBit (x : Bits m) (i : Address m) : Bool := (word x).get (i.cast (fixed_length x).symm)

theorem rawBit_eq (x : Bits m) (i : Address m) : rawBit x i=physical x i := (physical_get x i).symm

private theorem raw_local (m : ℕ) (i : Address m) :
    ∃s : Finset (Fin m),s.card≤1 ∧ Depends s (fun x=>rawBit x i) := by
  simpa only [rawBit_eq] using physical_local m i

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem raw_lower (r : Reader (Address m) K) (gate : ℕ→Address m→Bool→K→ₗᵢ[ℂ]K)
    (test : Measurement (State (Address m) K) H) (t : ℕ)
    (yes : ∀x,HistoryCNF.binarySATLanguage (word x)=true → 2/3≤probability test (run r gate (rawBit x) t))
    (no : ∀x,HistoryCNF.binarySATLanguage (word x)=false → probability test (run r gate (rawBit x) t)≤1/3) :
    m≤2*t := by
  apply lower r gate rawBit (raw_local m) test t (1/2)
  · intro x odd
    have := yes x ((decision x).trans odd)
    linarith
  · intro x even
    have := no x ((decision x).trans even)
    linarith

/-- The usual coherent XOR oracle on a qubit with arbitrary additional
work space is a special case of the address-controlled isometry model. -/
theorem coherent_bit_lower (r : Reader (Address m) (State Bool K))
    (test : Measurement (State (Address m) (State Bool K)) H) (t : ℕ)
    (yes : ∀x,HistoryCNF.binarySATLanguage (word x)=true →
      2/3≤probability test (run r (fun _ _=>xorGate) (rawBit x) t))
    (no : ∀x,HistoryCNF.binarySATLanguage (word x)=false →
      probability test (run r (fun _ _=>xorGate) (rawBit x) t)≤1/3) : m≤2*t :=
  raw_lower r _ test t yes no

/-- Uniform average success is exactly one half under this query budget.
The numerator is the sum of each input's probability of a correct decision. -/
theorem uniform_success (r : Reader (Address m) K) (gate : ℕ→Address m→Bool→K→ₗᵢ[ℂ]K)
    (test : Measurement (State (Address m) K) H) (t : ℕ) (short : 2*t<m) :
    (∑x : Bits m,let p:=probability test (run r gate (rawBit x) t)
      if HistoryCNF.binarySATLanguage (word x) then p else 1-p)/(2:ℝ)^m=1/2 := by
  let p (x : Bits m) := probability test (run r gate (rawBit x) t)
  have deg := (born_degree r gate rawBit (raw_local m) test t).add (Degree.constant (t+t) (-(1/2):ℝ))
  have vanishes := parity_orthogonal deg (by omega)
  change contrast (fun x=>p x + -(1/2))=0 at vanishes
  have each (x : Bits m) : (if total x then p x else 1-p x)=
      (1/2 : ℝ)+(if total x then p x + -(1/2) else -(p x + -(1/2))) := by
    cases h : total x <;> simp [h]
    ring
  change (∑x : Bits m,if HistoryCNF.binarySATLanguage (word x) then p x else 1-p x)/_=_
  simp only [decision,each,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ]
  change ((Fintype.card (Bits m)) • (1/2:ℝ)+contrast (fun x=>p x + -(1/2)))/_=_
  rw [vanishes,add_zero]
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

end
end PhysicalPnp.QuantumRawParity
