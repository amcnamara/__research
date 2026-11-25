import PhysicalPnp.IncidenceBagColorMenuQuantumBasis

/-! Physical implementation of readout trees using Kraus measurement
operators. A history retains its chronological product K. Its probability
is tr(K ρ K†), and a complete instrument partitions K†K into the pulled-back
effects of its possible outcomes. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum
open Matrix
open scoped Matrix ComplexOrder
open QuantumSearchMixedAdvice (Density)

noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

def effect (K : Op J) : Positive J := ⟨Kᴴ*K,Matrix.posSemidef_conjTranspose_mul_self K⟩

omit [DecidableEq J] in
theorem weight_history (K : Op J) (ρ : Density J) :
    (K * ρ.op * Kᴴ).trace.re = born ρ (effect K) := by
  unfold born effect
  rw [Matrix.trace_mul_cycle',Matrix.mul_assoc]

structure Instrument (J : Type*) [Fintype J] [DecidableEq J] (m : ℕ) where
  branch : Fin m → Op J
  normalized : ∑ i,(branch i)ᴴ * branch i=1

theorem splits (A : Instrument J m) (K : Op J) :
    (∑i,(effect (A.branch i*K)).val)=(effect K).val := by
  calc
    _=∑i,Kᴴ*((A.branch i)ᴴ * A.branch i)*K := by simp [effect,Matrix.mul_assoc]
    _=Kᴴ*(∑i,(A.branch i)ᴴ*A.branch i)*K := by rw [←Finset.sum_mul,Finset.mul_sum]
    _=_ := by rw [A.normalized]; simp [effect]

inductive Device (J : Type*) [Fintype J] [DecidableEq J] (t : ℕ) : ℕ → Type _ where
  | stop {q} (ps : Channel.MenuList t) : Device J t q
  | reply {q} (ask : Word→Bool) (next : Bool→Device J t q) : Device J t (q+1)
  | measure {q m} (A : Instrument J m) (next : Fin m→Device J t q) : Device J t q

def interpret (d : Device J t q) (K : Op J) : Read J t q (effect K) :=
  match d with
  | .stop ps=>.stop ps
  | .reply ask next=>.reply ask (fun b=>interpret (next b) K)
  | .measure A next=>.measure (fun i=>effect (A.branch i*K)) (splits A K)
    (fun i=>interpret (next i) (A.branch i*K))

def readout (d : Device J t q) : Read J t q (identity J) := by
  have init : effect (1 : Op J)=identity J := by apply Subtype.ext; simp [effect,identity]
  exact init ▸ interpret d 1

theorem measured_cap (d : Device J t q) (send : Bits k→Density J) :
    average (readout d) send ≤ min 1 ((Fintype.card J : ℝ)*2^q*t/2^k) := average_cap _ _

end
end PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum
