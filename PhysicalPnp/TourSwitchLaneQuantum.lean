import PhysicalPnp.TourSwitchLaneChannel
import PhysicalPnp.FixedSearchFingerprintExact
import PhysicalPnp.QuantumSearchMixedAdviceRank

/-! Zero-error one-way quantum communication for the two-layer raw lane files.
The receiver gets a single finite complex register prepared by the sender and
chooses an arbitrary binary POVM from its local suffix. The register is their
entire shared quantum resource. -/
namespace PhysicalPnp.TourSwitchLaneQuantum

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace
open TourSwitchLaneChannel (LanePerm Tour)
open FixedSearchFingerprint (Effect ketProbability mixedProbability)
open QuantumSearchRegister (Memory mode)
open QuantumSearchMixedAdvice (Density spectral)
open private zero_action mixed_expansion from PhysicalPnp.FixedSearchFingerprintExact

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

def other (E : Effect J) : Effect J :=
  ⟨1-E.op,E.complement,by simpa using E.positive⟩

private theorem complement_ket (E : Effect J) (v : Memory J) (unit : ‖v‖=1) :
    ketProbability (other E) v=1-ketProbability E v := by
  have norm : ((star (fun j=>v j)) ⬝ᵥ (fun j=>v j)).re=1 := by
    rw [dotProduct_comm]
    change (⟪v,v⟫_ℂ).re=1
    rw [inner_self_eq_norm_sq_to_K,unit]
    norm_num
  simp only [ketProbability,other,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,Complex.sub_re,norm]

private theorem complement_mixed (E : Effect J) (ρ : Density J) :
    mixedProbability (other E) ρ=1-mixedProbability E ρ := by
  simp [mixedProbability,other,Matrix.mul_sub,Matrix.trace_sub,ρ.trace_one]

/-- A unit vector giving probability one is a 1-eigenvector of the effect.
A zero-probability vector is in its kernel. Hermiticity makes them orthogonal. -/
theorem separated (E : Effect J) (v w : Memory J) (unit : ‖v‖=1)
    (yes : ketProbability E v=1) (no_ : ketProbability E w=0) : ⟪v,w⟫_ℂ=0 := by
  have null := (zero_action E _).mp no_
  have rejected : ketProbability (other E) v=0 := by rw [complement_ket E v unit,yes,sub_self]
  have fixed := (zero_action (other E) _).mp rejected
  change (1-E.op) *ᵥ (fun j=>v j)=0 at fixed
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at fixed
  change (fun j=>w j) ⬝ᵥ star (fun j=>v j)=0
  rw [dotProduct_comm]
  conv_lhs => lhs; rw [fixed]
  rw [Matrix.star_mulVec,E.positive.1.eq,← Matrix.dotProduct_mulVec,null,dotProduct_zero]

def verdict (p r : LanePerm k) : ℝ := if (TourSwitchLaneChannel.direct p r).value then 1 else 0

private theorem verdict_yes (p r : LanePerm k) (h : Tour p r) : verdict p r=1 := by
  have pos : (TourSwitchLaneChannel.direct p r).value=true := (TourSwitchLaneChannel.direct_exact k p r).mpr h
  simp [verdict,pos]

private theorem verdict_no (p r : LanePerm k) (h : ¬Tour p r) : verdict p r=0 := by
  have neg : ¬(TourSwitchLaneChannel.direct p r).value=true := fun yes=>h ((TourSwitchLaneChannel.direct_exact k p r).mp yes)
  simp [verdict,neg]

def ExactPure (send : LanePerm k→Memory J) (read : LanePerm k→Effect J) : Prop :=
  (∀p,‖send p‖=1) ∧ ∀p r,ketProbability (read r) (send p)=verdict p r

def ExactMixed (send : LanePerm k→Density J) (read : LanePerm k→Effect J) : Prop :=
  ∀p r,mixedProbability (read r) (send p)=verdict p r

theorem pure_orthonormal (hk : 2≤k) {send : LanePerm k→Memory J} {read : LanePerm k→Effect J}
    (ok : ExactPure send read) : Orthonormal ℂ send := by
  refine ⟨ok.1,fun {p q} ne=>?_⟩
  obtain ⟨r,yes,no_⟩ := TourSwitchLaneChannel.separate hk ne
  exact separated (read r) _ _ (ok.1 p) ((ok.2 p r).trans (verdict_yes _ _ yes))
    ((ok.2 q r).trans (verdict_no _ _ no_))

theorem pure_lower (hk : 2≤k) {send : LanePerm k→Memory J} {read : LanePerm k→Effect J}
    (ok : ExactPure send read) : k.factorial≤Fintype.card J := by
  simpa only [Fintype.card_perm,Fintype.card_fin,finrank_euclideanSpace] using
    (pure_orthonormal hk ok).linearIndependent.fintype_card_le_finrank

private theorem zero_mode (E : Effect J) (ρ : Density J) (zero : mixedProbability E ρ=0)
    (a : J) (occurs : 0<(spectral ρ).weight a) :
    ketProbability E ((spectral ρ).ket a)=0 := by
  have nonneg (j : J) : 0≤ketProbability E ((spectral ρ).ket j) := E.positive.re_dotProduct_nonneg _
  have bound := Finset.single_le_sum (f:=fun j=>(spectral ρ).weight j*ketProbability E ((spectral ρ).ket j))
    (fun j _=>mul_nonneg ((spectral ρ).nonneg j) (nonneg j)) (Finset.mem_univ a)
  rw [←mixed_expansion E ρ,zero] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound occurs) (nonneg a)

private theorem one_mode (E : Effect J) (ρ : Density J) (one : mixedProbability E ρ=1)
    (a : J) (occurs : 0<(spectral ρ).weight a) :
    ketProbability E ((spectral ρ).ket a)=1 := by
  have opposite : mixedProbability (other E) ρ=0 := by rw [complement_mixed,one,sub_self]
  have zero := zero_mode (other E) ρ opposite a occurs
  rw [complement_ket E _ ((spectral ρ).unit a),sub_eq_zero] at zero
  exact zero.symm

theorem support_orthogonal (hk : 2≤k) {send : LanePerm k→Density J} {read : LanePerm k→Effect J}
    (ok : ExactMixed send read) {p q : LanePerm k} (ne : p≠q) (a b : J)
    (ha : 0<(spectral (send p)).weight a) (hb : 0<(spectral (send q)).weight b) :
    ⟪(spectral (send p)).ket a,(spectral (send q)).ket b⟫_ℂ=0 := by
  obtain ⟨r,yes,no_⟩ := TourSwitchLaneChannel.separate hk ne
  exact separated (read r) _ _ ((spectral (send p)).unit a)
    (one_mode _ _ ((ok p r).trans (verdict_yes _ _ yes)) a ha)
    (zero_mode _ _ ((ok q r).trans (verdict_no _ _ no_)) b hb)

end
end PhysicalPnp.TourSwitchLaneQuantum
