import PhysicalPnp.QuantumCoolingPinned
import PhysicalPnp.QuantumCoolingCapacity
import PhysicalPnp.QuantumCoolingPermutationSwap
import PhysicalPnp.QuantumCoolingPermutationBorn
import PhysicalPnp.PairHiddenQuantumSAT

/-! Compare the ordinary witness of the signed unit formula to preparation
from a maximally mixed system, a single pure auxiliary basis state, and
an arbitrary closed joint unitary. The graph-basis specialization retains
the actual commuting clause Hamiltonian on five-qubit pentagons. -/
namespace PhysicalPnp.QuantumCoolingPinned

open Std.Sat (CNF)
open QuantumCoolingCapacity (Joint)
open PairHiddenQuantumTensor (Site)
abbrev Label (b : ℕ) := PairHiddenQuantumTensor.Word b

def good (w : Bits n) : Finset (Bits n) := Finset.univ.filter (fun x => (formula w).eval x)

theorem good_singleton (w : Bits n) : good w={w} := by
  ext x
  simp [good,model_iff]

theorem closed (w : Bits n) (U : Joint (Bits n) (Bits a)) (seed : Bits a)
    (target : 4/5 ≤ QuantumCoolingCapacity.success U seed (good w)) : n≤a := by
  rw [good_singleton] at target
  exact QuantumCoolingCapacity.four_fifths_qubits U seed w (by simp [Fintype.card_fun])
    (by simp [Fintype.card_fun]) target

/-- Materialize the signs once for indexed access by the preparation circuit. -/
def fromRaw (n : ℕ) (src : Word) : Bits n :=
  let signs := (scan .top src).1.toArray
  fun i => signs[i.val]?.getD false

theorem fromRaw_eq (w : Bits n) : fromRaw n (HistoryCNF.serialize (formula w))=w := by
  funext i
  simp [fromRaw,(ordinary_witness w).1,i.isLt]

def rawCircuit (n : ℕ) (src : Word) : List (QuantumCoolingPermutation.Gate n) :=
  let signs := (scan .top src).1.toArray
  QuantumCoolingPermutation.circuit (fun i : Fin n => signs[i.val]?.getD false)

/-- Exactly n pure auxiliary bits suffice on the label registers. SWAP and
conditional NOT retain the old system in the reservoir. The gate count covers
these registers in the chosen basis. The target is read from the input file. -/
theorem clean_circuit (w x : Bits n) :
    let gates := rawCircuit n (HistoryCNF.serialize (formula w))
    QuantumCoolingPermutation.run gates (x,fun _ => false)=(w,x) ∧ gates.length≤2*n := by
  change (QuantumCoolingPermutation.run (QuantumCoolingPermutation.circuit (fromRaw n _)) _=(w,x)) ∧
    (QuantumCoolingPermutation.circuit (fromRaw n _)).length≤2*n
  rw [fromRaw_eq]
  refine ⟨QuantumCoolingPermutation.clean_prepare ..,?_⟩
  rw [QuantumCoolingPermutation.gate_count]
  have le := List.countP_le_length (p:=w) (l:=List.finRange n)
  simp only [List.length_finRange] at le
  omega

theorem clean_certain (w : Bits n) :
    QuantumCoolingCapacity.success
      (QuantumCoolingPermutation.asUnitary (QuantumCoolingPermutation.knownWord
        (fromRaw n (HistoryCNF.serialize (formula w))))) (fun _ => false) (good w)=1 := by
  rw [fromRaw_eq,good_singleton]
  exact QuantumCoolingPermutation.known_certain w

def number (b : ℕ) : Site b ≃ Fin (5*b) := finProdFinEquiv.trans (finCongr (Nat.mul_comm b 5))

def graphFormula (w : Bits (5*b)) : CNF (Site b) := (formula w).relabel (number b).symm

def graphCost (w : Bits (5*b)) (x : Label b) : ℕ :=
  HotReadout.violations (formula w) (PairHiddenQuantumTensor.bits b x)

private theorem renumber (F : CNF α) (ren : α→β) (x : β→Bool) :
    HotReadout.violations (F.relabel ren) x=HotReadout.violations F (x ∘ ren) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [CNF.relabel_cons, HotReadout.violations, List.filter_cons, CNF.Clause.eval_relabel] at ih ⊢
    cases c.eval (x ∘ ren) <;> simp [ih]

theorem eigen (w : Bits (5*b)) (x : Label b) :
    PairHiddenQuantumSAT.hamiltonian (graphFormula w) (PairHiddenQuantumSAT.graph x) =
      (graphCost w x:ℂ) • PairHiddenQuantumSAT.graph x := by
  rw [PairHiddenQuantumSAT.hamiltonian_eigen, graphFormula, renumber]
  rfl

theorem graph_zero (w : Bits (5*b)) (x : Label b) :
    graphCost w x=0 ↔ x=(PairHiddenQuantumTensor.bits b).symm w := by
  exact (zero_iff ..).trans (PairHiddenQuantumTensor.bits b).apply_eq_iff_eq_symm_apply

theorem graph_partition (w : Bits (5*b)) (q : ℚ) : Gibbs.partition (graphCost w) q=(1+q)^(5*b) := by
  rw [← partition w]
  exact (PairHiddenQuantumTensor.bits b).sum_comp (fun x => q^HotReadout.violations (formula w) x)

theorem graph_success (w : Bits (5*b)) (q : ℚ) :
    PairHiddenQuantumCold.success (graphCost w) q=1/(1+q)^(5*b) := by
  simp [PairHiddenQuantumCold.success, PairHiddenQuantumCold.outcome_eq, graph_partition, graph_zero,
    (graph_zero w _).mpr rfl]

theorem graph_closed (w : Bits (5*b)) (U : Joint (Label b) (Bits a)) (seed : Bits a)
    (target : 4/5 ≤ QuantumCoolingCapacity.success U seed (Finset.univ.filter (fun x => graphCost w x=0))) :
    5*b≤a := by
  have eq : (Finset.univ.filter (fun x => graphCost w x=0))={(PairHiddenQuantumTensor.bits b).symm w} := by
    ext x
    simp [graph_zero]
  rw [eq] at target
  exact QuantumCoolingCapacity.four_fifths_qubits U seed _ (PairHiddenQuantumTensor.word_count b)
    (by simp [Fintype.card_fun]) target

theorem cold_requires (w : Bits (5*b)) (U : Joint (Label b) (Bits a)) (seed : Bits a)
    (prepares : QuantumCoolingCapacity.success U seed (Finset.univ.filter (fun x => graphCost w x=0)) =
      (PairHiddenQuantumCold.success (graphCost w) (PairHiddenQuantumCold.cold b):ℝ)) : 5*b≤a := by
  apply graph_closed w U seed
  rw [prepares]
  have h := (Rat.cast_le (K:=ℝ)).mpr (PairHiddenQuantumCold.reliable (graphCost w)
    ⟨_,(graph_zero w _).mpr rfl⟩)
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h

end PhysicalPnp.QuantumCoolingPinned
