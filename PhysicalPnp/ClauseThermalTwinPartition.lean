import PhysicalPnp.ClauseThermalTwin
import PhysicalPnp.Gibbs

/-! Summing over the independent private pairs gives one common multiplier
per host. This holds as a polynomial identity for every choice of public
host pins. Positive fugacity therefore preserves the entire normalized
host law. -/
namespace PhysicalPnp.ClauseThermalTwin

open LocalReferenceSpin (Formula)
open EqualityChainCut (violations)
open ClauseViolationMoments (Pins Extends)
open Polynomial
open scoped Polynomial

theorem fiber [CommSemiring R] (F : Formula n) (z : R) (x : Fin n→Bool) :
    (∑q : Fin n→Pair,z^violations (formula F) (assemble x q))=z^violations F x*(factor z)^n := by
  let cost (i : Fin n) (r : Pair) := localEnergy (x i) r.1+localEnergy (!(x i)) r.2
  have single (i : Fin n) : (∑r : Pair,z^cost i r)=factor z := local_sum z (x i)
  have independent : (∑q : Fin n→Pair,∏i,z^cost i (q i))=(factor z)^n := by
    calc
      _=∏i,∑r : Pair,z^cost i r := (Fintype.prod_sum (fun (i : Fin n) (r : Pair)=>z^cost i r)).symm
      _=_ := by simp only [single,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  calc
    _=∑q : Fin n→Pair, z^violations F x*(∏i,z^cost i (q i)) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [energy,pow_add,Finset.prod_pow_eq_pow_sum]
    _=_ := by rw [←Finset.mul_sum,independent]

theorem weighted [CommSemiring R] (F : Formula n) (z : R) (f : (Fin n→Bool)→R) :
    (∑y,f (project y)*z^violations (formula F) y)=(∑x,f x*z^violations F x)*(factor z)^n := by
  rw [←(coordinates n).sum_comp (fun y=>f (project y)*z^violations (formula F) y),Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  change (∑q : Fin n→Pair, f (project (assemble x q))*z^violations (formula F) (assemble x q))=_
  simp only [project_assemble,←Finset.mul_sum,fiber,mul_assoc]

theorem event [CommSemiring R] (F : Formula n) (z : R) (P : (Fin n→Bool)→Prop) [DecidablePred P] :
    (∑y,if P (project y) then z^violations (formula F) y else 0)=
      (∑x,if P x then z^violations F x else 0)*(factor z)^n := by
  simpa only [ite_mul,one_mul,zero_mul] using weighted F z (fun x=>if P x then 1 else 0)

def liftPins (pins : Pins n) : Pins (sites n) := pins.map (fun p=>(data n p.1,p.2))

theorem extends_lift (pins : Pins n) (y : Fin (sites n)→Bool) :
    Extends (liftPins pins) y ↔ Extends pins (project y) := by
  constructor
  · intro h p hp
    exact h _ (List.mem_map_of_mem (f:=fun t : Fin n×Bool=>(data n t.1,t.2)) hp)
  · intro h p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact h t ht

private theorem polynomial_sum (F : Formula n) (pins : Pins n) :
    ClauseSpectralThermal.partition F pins=∑x,if Extends pins x then (X:ℚ[X])^violations F x else 0 := by
  simp [ClauseSpectralThermal.partition,ClauseSpectralThermal.weighted]

/-- Host pins can be incomplete, repeated, or inconsistent. -/
theorem partition (F : Formula n) (pins : Pins n) :
    ClauseSpectralThermal.partition (formula F) (liftPins pins)=
      ClauseSpectralThermal.partition F pins * (factor (X : ℚ[X]))^n := by
  rw [polynomial_sum,polynomial_sum]
  simp_rw [extends_lift]
  exact event F X (Extends pins)

theorem gibbs_partition (F : Formula n) (z : ℚ) :
    Gibbs.partition (violations (formula F)) z=Gibbs.partition (violations F) z*(factor z)^n := by
  simpa only [Gibbs.partition,one_mul] using weighted F z (fun _=>1)

theorem factor_pos {z : ℚ} (hz : 0<z) : 0<factor z :=
  mul_pos (Gibbs.partition_pos (localEnergy false) hz) (Gibbs.partition_pos (localEnergy true) hz)

/-- Any rational-valued observable of the original sites has its original
normalized mean, including indicator functions of arbitrary events. -/
theorem gibbs_mean (F : Formula n) {z : ℚ} (hz : 0<z) (f : (Fin n→Bool)→ℚ) :
    (∑y,f (project y)*z^violations (formula F) y)/Gibbs.partition (violations (formula F)) z=
      (∑x,f x*z^violations F x)/Gibbs.partition (violations F) z := by
  rw [weighted,gibbs_partition]
  exact mul_div_mul_right _ _ (pow_ne_zero n (factor_pos hz).ne')

theorem gibbs_event (F : Formula n) {z : ℚ} (hz : 0<z) (P : (Fin n→Bool)→Prop) [DecidablePred P] :
    (∑y,if P (project y) then z^violations (formula F) y else 0)/Gibbs.partition (violations (formula F)) z=
      (∑x,if P x then z^violations F x else 0)/Gibbs.partition (violations F) z := by
  simpa only [ite_mul,one_mul,zero_mul] using gibbs_mean F hz (fun x=>if P x then 1 else 0)

theorem eval_factor (z : ℚ) : (factor (X : ℚ[X])).eval z=factor z := by
  simp [factor,localWeight,eval_finset_sum]

theorem model_count (F : Formula n) :
    ClauseSpectralCompleteness.modelCount (formula F)=ClauseSpectralCompleteness.modelCount F*648^n := by
  have h := congrArg (fun p : ℚ[X]=>p.eval 0) (partition F [])
  simp only [liftPins,List.map_nil,ClauseSpectralThermal.ground,eval_mul,eval_pow,eval_factor,factor_zero] at h
  exact_mod_cast h

theorem ground_fiber (F : Formula n) (x : Fin n→Bool) :
    (Finset.univ.filter (fun q : Fin n→Pair=>(formula F).eval (assemble x q))).card=
      if F.eval x then 648^n else 0 := by
  have h:=fiber F (0:ℕ) x
  simp only [zero_pow_eq,EqualityChainCut.zero_violations,factor_zero] at h
  rw [←Finset.sum_filter] at h
  cases sat : F.eval x <;> simpa [sat] using h

end PhysicalPnp.ClauseThermalTwin
