import PhysicalPnp.VerifierMaskPhysicalWindow
import PhysicalPnp.FixedSearchFingerprintExact
import PhysicalPnp.WarmMeasurement

/-! Any joint two-outcome quantum measurement on independent diagonal flags
is a randomized decision on their classical bit string. The diagonal entries
of the positive accepting effect give the conditional probabilities. -/
namespace PhysicalPnp.VerifierMaskFlagMeasurement

open scoped BigOperators Matrix ComplexOrder
open Matrix
open FixedSearchFingerprint (Effect)
open Precision (Probability ShotTest)
noncomputable section

abbrev Transcript (q : ℕ) := Fin q → Bool

/-- Matrix entries of a tensor power in the ordered bit-string basis. -/
def copies (q : ℕ) (ρ : Matrix Bool Bool ℂ) : Matrix (Transcript q) (Transcript q) ℂ :=
  fun x y=>∏i,ρ (x i) (y i)

def qubit (p : ℝ) : Matrix Bool Bool ℂ :=
  diagonal (fun b : Bool=>if b then (p:ℂ) else 1-(p:ℂ))

def chance (p : ℝ) (b : Bool) := if b then p else 1-p
def weight (p : ℝ) (u : Transcript q) := ∏i,chance p (u i)

private theorem bit_entry (p : ℝ) (b : Bool) : qubit p b b=(chance p b:ℂ) := by
  cases b <;> simp [qubit,chance]

theorem diagonal_copies (q : ℕ) (p : ℝ) :
    copies q (qubit p)=diagonal (fun u=>(weight p u:ℂ)) := by
  ext u v
  by_cases same : u=v
  · subst v
    simp [copies,bit_entry,weight]
  · obtain ⟨i,ne⟩:=Function.ne_iff.mp same
    rw [diagonal_apply_ne _ same]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ ne)

private theorem diagonal_nonnegative {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℂ)
    (positive : A.PosSemidef) (j : J) : 0≤(A j j).re := by
  simpa only [mulVec_single_one,←Pi.single_star,star_one,single_dotProduct,one_mul,transpose_apply]
    using positive.re_dotProduct_nonneg (Pi.single j 1)

def response (E : Effect (Transcript q)) (u : Transcript q) : Probability :=
  ⟨(E.op u u).re,diagonal_nonnegative _ E.positive _,by
    have h:=diagonal_nonnegative _ E.complement u
    simpa using h⟩

def probability (E : Effect (Transcript q)) (ρ : Matrix Bool Bool ℂ) : ℝ :=
  ((copies q ρ) * E.op).trace.re

theorem probability_eq (E : Effect (Transcript q)) (p : ℝ) :
    probability E (qubit p)=∑u,weight p u*(response E u).val := by
  rw [probability,diagonal_copies,Matrix.trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp [Matrix.diag,Matrix.diagonal_mul,response]

private theorem cons_weight (p : ℝ) (b : Bool) (v : Transcript q) :
    weight p (Fin.cons b v)=chance p b*weight p v := by
  rw [weight,Fin.prod_univ_succ]
  rfl

private theorem decoder (q : ℕ) (f : Transcript q→Probability) (p : ℝ) :
    (WarmMeasurement.fromTranscript q f).accept p = ∑u,weight p u*(f u).val := by
  induction q with
  | zero =>
    simp [WarmMeasurement.fromTranscript,ShotTest.accept,weight,Fintype.sum_unique]
    exact congrArg (fun t=>(f t).val) (Subsingleton.elim _ _)
  | succ q ih =>
    let order := Fin.consEquiv (n:=q) (fun _=>Bool)
    rw [←order.sum_comp (fun u=>weight p u*(f u).val),Fintype.sum_prod_type,Fintype.sum_bool]
    change _=(∑t : Transcript q,weight p (Fin.cons true t)*(f (Fin.cons true t)).val)+
      ∑t : Transcript q,weight p (Fin.cons false t)*(f (Fin.cons false t)).val
    simp only [WarmMeasurement.fromTranscript,ShotTest.accept,ih,cons_weight,chance,↓reduceIte,Bool.false_eq_true]
    simp only [Finset.mul_sum,mul_assoc,add_comm]

/-- This one shot-test represents the joint quantum measurement
simultaneously at every flag probability, including the quiet source. -/
theorem classical_equivalent (E : Effect (Transcript q)) :
    ∃t : ShotTest q,∀p : ℝ,t.accept p=probability E (qubit p) :=
  ⟨WarmMeasurement.fromTranscript q (response E),fun p=>(decoder ..).trans (probability_eq E p).symm⟩

theorem window_lower (y : Word) (inWindow : VerifierMaskPhysicalWindow.Window y) (E : Effect (Transcript q))
    (quiet : probability E (qubit 0)≤1/3)
    (lit : 2/3≤probability E (qubit (VerifierMaskSlotSuperposition.born y))) :
    (8/3:ℝ)^(y.length/15)≤2*q := by
  obtain ⟨t,same⟩:=classical_equivalent E
  exact VerifierMaskPhysicalWindow.shots y inWindow t (by rwa [same]) (by rwa [same])

end
end PhysicalPnp.VerifierMaskFlagMeasurement
