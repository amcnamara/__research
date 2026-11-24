import PhysicalPnp.OracleCoherentExperimentWorlds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A particular pair of different memories can be distinguished exactly
if an address of disagreement is supplied. A definite, arbitrarily long
address has zero Shannon entropy for the address measurement. -/
namespace PhysicalPnp.OracleCoherentExperiment

open OraclePhysical (Oracle)
open QuantumSearchDecision (Measurement probability)
noncomputable section

def basis (w : Word) (b : Bool) : State ℂ :=
  lp.single 2 w (EuclideanSpace.single b (1 : ℂ))

private theorem basis_norm (w : Word) (b : Bool) : ‖basis w b‖ = 1 := by
  rw [basis,lp.norm_single (by norm_num),EuclideanSpace.norm_single,norm_one]

theorem address_mass (w v : Word) (b : Bool) :
    ‖(basis w b) v‖^2 = if v=w then 1 else 0 := by
  by_cases h : v=w
  · subst v
    rw [basis,lp.single_apply_self,EuclideanSpace.norm_single,norm_one]
    simp
  · rw [basis,lp.single_apply_ne _ _ _ h,if_neg h]
    simp

/-- The entropy sum converges to zero in nats. -/
theorem basis_entropy (w : Word) (b : Bool) :
    HasSum (fun v : Word => Real.negMulLog (‖(basis w b) v‖^2)) 0 := by
  convert (hasSum_zero : HasSum (fun _ : Word => (0:ℝ)) 0) using 1
  ext v
  rw [address_mass]
  split <;> simp

theorem basis_length (w : Word) (b : Bool) (E : ℝ) : MomentBound (basis w b) E ↔ w.length ≤ E := by
  constructor
  · intro h
    have bound := h {w}
    simpa [address_mass] using bound
  · intro h s
    by_cases seen : w∈s
    · simpa [address_mass,mul_ite,seen] using h
    · have nonnegative : 0 ≤ E := (Nat.cast_nonneg _).trans h
      simpa [address_mass,mul_ite,seen] using nonnegative

def knownReader (w : Word) : Reader ℂ := ⟨basis w false,basis_norm ..,fun _ => LinearIsometry.id⟩

/-- Project onto the basis outcome with this word and a positive reply. -/
def knownDetector (w : Word) : Measurement (State ℂ) ℂ where
  accept := { toFun := fun x => x w true, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  contracts x := (PiLp.norm_apply_le (x w) true).trans (lp.norm_apply_le_norm (by norm_num) x w)

theorem known_answer (a : Oracle) (w : Word) :
    probability (knownDetector w) (run (knownReader w) a 1) = if a w then 1 else 0 := by
  change ‖query a (basis w false) w true‖^2 = _
  rw [query_apply,basis,lp.single_apply_self]
  cases h : a w <;> simp [EuclideanSpace.single_apply]

/-- The probe is selected after fixing the pair. Exact knowledge of its
address can carry arbitrarily much length despite zero address entropy. -/
theorem known_pair (a b : Oracle) (B : ℕ) (agree : Agrees B a b) (different : a ≠ b) :
    ∃ w : Word, B < w.length ∧
      |probability (knownDetector w) (run (knownReader w) a 1) -
       probability (knownDetector w) (run (knownReader w) b 1)| = 1 := by
  obtain ⟨w,mismatch⟩ : ∃w, a w ≠ b w := by
    by_contra! identical
    exact different (funext identical)
  refine ⟨w,lt_of_not_ge (fun short => mismatch (agree w short)),?_⟩
  rw [known_answer,known_answer]
  cases ha : a w <;> cases hb : b w <;> simp_all

end
end PhysicalPnp.OracleCoherentExperiment
