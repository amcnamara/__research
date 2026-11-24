import PhysicalPnp.ClauseThermalTwinPartition
import Mathlib.Analysis.SpecialFunctions.Exp

/-! At real fugacity, normalization preserves all host observations.
Conditioning may refer to any event of positive probability on the
original sites. In particular a physical inverse temperature and coupling
give the positive fugacity exp(−βJ). -/
namespace PhysicalPnp.ClauseThermalTwin

open LocalReferenceSpin (Formula)
open EqualityChainCut (violations)

theorem real_factor_pos {z : ℝ} (hz : 0<z) : 0<factor z := by
  have single (b : Bool) : 0<localWeight z b :=
    Finset.sum_pos (fun _ _=>pow_pos hz _) Finset.univ_nonempty
  exact mul_pos (single false) (single true)

theorem real_sector_pos (F : Formula n) {z : ℝ} (hz : 0<z) (P : (Fin n→Bool)→Prop) [DecidablePred P]
    (witness : ∃x,P x) : 0 < ∑x,if P x then z^violations F x else 0 := by
  obtain ⟨x,hx⟩ := witness
  exact Finset.sum_pos' (fun y _=>by split <;> positivity) ⟨x,Finset.mem_univ x,by simpa [hx] using pow_pos hz (violations F x)⟩

/-- Source and decorated means conditional on the same observable host event. -/
theorem real_conditional_mean (F : Formula n) {z : ℝ} (hz : 0<z) (P : (Fin n→Bool)→Prop) [DecidablePred P]
    (f : (Fin n→Bool)→ℝ) :
    (∑y,if P (project y) then f (project y)*z^violations (formula F) y else 0)/
      (∑y,if P (project y) then z^violations (formula F) y else 0)=
      (∑x,if P x then f x*z^violations F x else 0)/(∑x,if P x then z^violations F x else 0) := by
  have mass := event F z P
  have obs := weighted F z (fun x=>if P x then f x else 0)
  simp only [ite_mul,zero_mul] at obs
  rw [obs,mass]
  exact mul_div_mul_right _ _ (pow_ne_zero n (real_factor_pos hz).ne')

theorem real_mean (F : Formula n) {z : ℝ} (hz : 0<z) (f : (Fin n→Bool)→ℝ) :
    (∑y,f (project y)*z^violations (formula F) y)/(∑y,z^violations (formula F) y)=
      (∑x,f x*z^violations F x)/(∑x,z^violations F x) := by
  simpa using real_conditional_mean F hz (fun _=>True) f

theorem real_event (F : Formula n) {z : ℝ} (hz : 0<z) (P : (Fin n→Bool)→Prop) [DecidablePred P] :
    (∑y,if P (project y) then z^violations (formula F) y else 0)/(∑y,z^violations (formula F) y)=
      (∑x,if P x then z^violations F x else 0)/(∑x,z^violations F x) := by
  simpa only [ite_mul,one_mul,zero_mul] using real_mean F hz (fun x=>if P x then 1 else 0)

theorem boltzmann_mean (F : Formula n) (β J : ℝ) (f : (Fin n→Bool)→ℝ) :
    let z:=Real.exp (-(β*J))
    (∑y,f (project y)*z^violations (formula F) y)/(∑y,z^violations (formula F) y)=
      (∑x,f x*z^violations F x)/(∑x,z^violations F x) :=
  real_mean F (Real.exp_pos _) f

theorem boltzmann_event (F : Formula n) (β J : ℝ) (P : (Fin n→Bool)→Prop) [DecidablePred P] :
    let z:=Real.exp (-(β*J))
    (∑y,if P (project y) then z^violations (formula F) y else 0)/(∑y,z^violations (formula F) y)=
      (∑x,if P x then z^violations F x else 0)/(∑x,z^violations F x) :=
  real_event F (Real.exp_pos _) P

end PhysicalPnp.ClauseThermalTwin
