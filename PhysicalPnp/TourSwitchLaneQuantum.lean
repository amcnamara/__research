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


theorem rank_sum (hk : 2≤k) {send : LanePerm k→Density J} {read : LanePerm k→Effect J}
    (ok : ExactMixed send read) : (∑p,(send p).op.rank)≤Fintype.card J := by
  classical
  let S := (p : LanePerm k) × {j : J // (send p).positive.1.eigenvalues j≠0}
  let v : S→Memory J := fun s=>(spectral (send s.1)).ket s.2.1
  have ortho : Orthonormal ℂ v := by
    refine ⟨fun s=>(spectral (send s.1)).unit _,?_⟩
    rintro ⟨p,a⟩ ⟨q,b⟩ ne
    by_cases same : p=q
    · subst q
      have ab : a.val≠b.val := fun h=>ne (by rw [Subtype.ext h])
      exact (send p).positive.1.eigenvectorBasis.orthonormal.2 ab
    · exact support_orthogonal hk ok same a.val b.val
        (lt_of_le_of_ne ((spectral (send p)).nonneg _) a.property.symm)
        (lt_of_le_of_ne ((spectral (send q)).nonneg _) b.property.symm)
  have count := ortho.linearIndependent.fintype_card_le_finrank
  change Fintype.card ((p : LanePerm k) × {j : J // (send p).positive.1.eigenvalues j≠0})≤_ at count
  simpa only [Fintype.card_sigma,finrank_euclideanSpace,← Matrix.IsHermitian.rank_eq_card_non_zero_eigs] using count

theorem mixed_lower (hk : 2≤k) {send : LanePerm k→Density J} {read : LanePerm k→Effect J}
    (ok : ExactMixed send read) : k.factorial≤Fintype.card J := by
  have count := Finset.sum_le_sum (s:=Finset.univ) (fun (p : LanePerm k) _=>QuantumSearchMixedAdvice.rank_positive (send p))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_perm,Fintype.card_fin] using
    count.trans (rank_sum hk ok)

theorem pure_at_saturation (hk : 2≤k) {send : LanePerm k→Density J} {read : LanePerm k→Effect J}
    (ok : ExactMixed send read) (full : Fintype.card J=k.factorial) (p : LanePerm k) :
    (send p).op.rank=1 := by
  have low (q : LanePerm k) (_ : q∈Finset.univ) := QuantumSearchMixedAdvice.rank_positive (send q)
  have dim : (∑_ : LanePerm k,(1:ℕ))=Fintype.card J := by simp [full,Fintype.card_perm]
  have total := le_antisymm (Finset.sum_le_sum low) ((rank_sum hk ok).trans_eq dim.symm)
  exact ((Finset.sum_eq_sum_iff_of_le low).mp total p (Finset.mem_univ _)).symm

private def entry (b : Bool) : ℂ := if b then 1 else 0

def detector (f : J→Bool) : Effect J where
  op := Matrix.diagonal (fun i=>entry (f i))
  positive := Matrix.PosSemidef.diagonal (fun i=>by cases h:f i <;> simp [entry,h])
  complement := by
    rw [←Matrix.diagonal_one,Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal (fun i=>by cases h:f i <;> simp [entry,h])

def basisState (i : J) : Density J where
  op := Matrix.diagonal (fun j=>if j=i then 1 else 0)
  positive := Matrix.PosSemidef.diagonal (fun j=>by split <;> simp)
  trace_one := by simp [Matrix.trace_diagonal]

theorem basis_read (f : J→Bool) (i : J) :
    mixedProbability (detector f) (basisState i)=if f i then 1 else 0 := by
  simp only [mixedProbability,detector,basisState,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  cases h:f i <;> simp [entry,h]

theorem mode_read (f : J→Bool) (i : J) :
    ketProbability (detector f) (mode i)=if f i then 1 else 0 := by
  cases h:f i <;> simp [ketProbability,detector,mode,EuclideanSpace.single_apply,
    dotProduct,Matrix.mulVec_diagonal,entry,h]

/-- Each classical message labels an orthogonal basis vector. The suffix
accepts the corresponding subset by a diagonal projector. -/
theorem pure_iff (hk : 2≤k) :
    (∃(send : LanePerm k→Memory J) (read : LanePerm k→Effect J),ExactPure send read) ↔
      k.factorial≤Fintype.card J := by
  constructor
  · rintro ⟨s,r,ok⟩; exact pure_lower hk ok
  · intro room
    obtain ⟨s,a,ok⟩ := (TourSwitchLaneChannel.alphabet_iff J hk).mpr room
    refine ⟨mode ∘ s,fun r=>detector (fun j=>a j r),fun p=>QuantumSearchRegister.mode_norm _,?_⟩
    intro p r
    have bit := Bool.eq_iff_iff.mpr ((ok p r).trans (TourSwitchLaneChannel.direct_exact k p r).symm)
    simp only [Function.comp_apply,mode_read,verdict]
    rw [bit]; rfl

theorem mixed_iff (hk : 2≤k) :
    (∃(send : LanePerm k→Density J) (read : LanePerm k→Effect J),ExactMixed send read) ↔
      k.factorial≤Fintype.card J := by
  constructor
  · rintro ⟨s,r,ok⟩; exact mixed_lower hk ok
  · intro room
    obtain ⟨s,a,ok⟩ := (TourSwitchLaneChannel.alphabet_iff J hk).mpr room
    refine ⟨basisState ∘ s,fun r=>detector (fun j=>a j r),?_⟩
    intro p r
    have bit := Bool.eq_iff_iff.mpr ((ok p r).trans (TourSwitchLaneChannel.direct_exact k p r).symm)
    simp only [Function.comp_apply,basis_read,verdict]
    rw [bit]; rfl

/-- Senders and effects may use their entire row-major half words. -/
def ExactFiles (k : ℕ) (send : Word→Density J) (read : Word→Effect J) : Prop :=
  ∀p r : LanePerm k,
    let yes := TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*k) (TourSwitchLaneChannel.file p r))
    let prob := mixedProbability (read (TourSwitchLaneChannel.half 1 r)) (send (TourSwitchLaneChannel.half 0 p))
    (yes → prob=1) ∧ (¬yes → prob=0)

theorem raw_mixed_iff (hk : 2≤k) :
    (∃(send : Word→Density J) (read : Word→Effect J),ExactFiles k send read) ↔ k.factorial≤Fintype.card J := by
  constructor
  · rintro ⟨s,a,ok⟩
    apply mixed_lower hk (send:=fun p=>s (TourSwitchLaneChannel.half 0 p))
      (read:=fun r=>a (TourSwitchLaneChannel.half 1 r))
    intro p r
    by_cases h : Tour p r
    · rw [verdict_yes _ _ h]
      exact (ok p r).1 ((TourSwitchLaneChannel.file_tour p r).mpr h)
    · rw [verdict_no _ _ h]
      exact (ok p r).2 (fun yes=>h ((TourSwitchLaneChannel.file_tour p r).mp yes))
  · intro room
    obtain ⟨s,a,ok⟩ := (mixed_iff (J:=J) hk).mpr room
    refine ⟨s ∘ TourSwitchLaneChannel.unpack k 0,a ∘ TourSwitchLaneChannel.unpack k 1,?_⟩
    intro p r
    dsimp only
    simp only [Function.comp_apply,TourSwitchLaneChannel.unpack_half,TourSwitchLaneChannel.file_tour,ok p r]
    exact ⟨verdict_yes p r,verdict_no p r⟩

theorem hundred_qubits (h : ℕ) :
    (∃(send : LanePerm 100→Density (Fin h→Bool)) (read : LanePerm 100→Effect (Fin h→Bool)),
      ExactMixed send read) ↔ 525≤h := by
  rw [mixed_iff (by decide : 2≤100),←TourSwitchLaneChannel.hundred_bits h,
    TourSwitchLaneChannel.bits_iff (by decide : 2≤100)]
  simp

end
end PhysicalPnp.TourSwitchLaneQuantum
