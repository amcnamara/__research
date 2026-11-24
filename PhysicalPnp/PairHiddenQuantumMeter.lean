import PhysicalPnp.PairHiddenQuantumTensorPairs
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The full two-qubit response of every diagonal mixture of graph-basis
states. The local meter may use any complex matrix; in particular it may
use any outcome effect of a physically admissible pair measurement. -/

namespace PhysicalPnp.PairHiddenQuantumMeter

open PairHiddenQuantumTensor (Site Word reducedDensity reduced_eq)

abbrev PairTable := Matrix (Bool×Bool) (Bool×Bool) ℂ

noncomputable def localMean (m : Word b) (i j : Site b) (E : PairTable) :=
  Matrix.trace (E*reducedDensity m i j)

theorem pure_mean (m : Word b) (i j : Site b) (distinct : i≠j) (E : PairTable) :
    localMean m i j E=(1/4:ℂ)*Matrix.trace E := by
  simp [localMean,reduced_eq m i j distinct,Matrix.mul_smul,Matrix.trace_smul]

def total (w : Word b→ℚ) := ∑m,w m

/-- Applying the pair effect to independently prepared members of the mixture. -/
noncomputable def ensemble (w : Word b→ℚ) (i j : Site b) (E : PairTable) :=
  (∑m,(w m:ℂ)*localMean m i j E)/(total w:ℂ)

theorem ensemble_eq (w : Word b→ℚ) (positive : 0<total w) (i j : Site b) (distinct : i≠j) (E : PairTable) :
    ensemble w i j E=(1/4:ℂ)*Matrix.trace E := by
  have nz : (total w:ℂ)≠0 := by exact_mod_cast positive.ne'
  apply (div_eq_iff nz).mpr
  rw [mul_comm ((1/4:ℂ)*Matrix.trace E)]
  simp [pure_mean _ i j distinct,←Finset.sum_mul,total]

structure Term (b : ℕ) where
  left : Site b
  right : Site b
  distinct : left≠right
  table : PairTable

noncomputable def response (m : Word b) (ts : List (Term b)) (constant : ℂ) :=
  constant+(ts.map (fun t=>localMean m t.left t.right t.table)).sum

theorem response_eq (m : Word b) (ts : List (Term b)) (c : ℂ) :
    response m ts c=c+(ts.map fun t=>(1/4:ℂ)*Matrix.trace t.table).sum := by
  unfold response
  congr 2
  exact List.map_congr_left (fun t _=>pure_mean m _ _ t.distinct _)

/-- Exact reproduction of a graph-basis spectrum by expectations of constant,
one- or two-site terms on this same set of qubits forces constant energy.
A unary matrix may be tensored with identity on a second site. -/
theorem constant_spectrum (E : Word b→ℂ) (ts : List (Term b)) (c : ℂ)
    (realizes : ∀m,E m=response m ts c) : ∀m n,E m=E n := by
  intro m n
  rw [realizes m,realizes n,response_eq,response_eq]

end PhysicalPnp.PairHiddenQuantumMeter
