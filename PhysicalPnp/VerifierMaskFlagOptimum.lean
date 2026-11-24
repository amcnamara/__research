import PhysicalPnp.VerifierMaskReadoutControl
import PhysicalPnp.VerifierMaskHornPaddingMassRepeat

/-! Exact feasibility of a collective binary flag measurement at two-sided
error one third. A diagonal effect reads any observed hit and accepts an
all-zero transcript with probability one third. It attains the same-file
lower frontier. -/
namespace PhysicalPnp.VerifierMaskFlagMeasurement

open scoped BigOperators Matrix ComplexOrder
open Matrix
open FixedSearchFingerprint (Effect)
open Precision (Probability)
open VerifierMaskFlagDensity (matrix matrix_eq)
open VerifierMaskCollectiveReadout (quiet quiet_state)
open VerifierMaskHornRepeat (pad)
open VerifierMaskSlotSuperposition (h born)
noncomputable section

/-- Realize any randomized classical record decoder as a binary quantum
effect. Positivity of the effect and its complement are both required. -/
def fromResponse (f : Transcript q → Probability) : Effect (Transcript q) where
  op := diagonal (fun u=>(f u:ℂ))
  positive := PosSemidef.diagonal (fun u=>Complex.zero_le_real.mpr (f u).property.1)
  complement := by
    have eq : (1:Matrix (Transcript q) (Transcript q) ℂ)-diagonal (fun u=>(f u:ℂ))=
        diagonal (fun u=>((1-(f u).val:ℝ):ℂ)) := by
      ext u v
      by_cases h : u=v <;> simp [h,Matrix.one_apply,Matrix.diagonal_apply]
    rw [eq]
    exact PosSemidef.diagonal (fun u=>Complex.zero_le_real.mpr (sub_nonneg.mpr (f u).property.2))

def allQuiet (q : ℕ) : Transcript q := fun _=>false
def chooseHit (a : Probability) (u : Transcript q) : Probability := if u=allQuiet q then a else ⟨1,by simp⟩

private theorem normalized (p : ℝ) (q : ℕ) : (∑u : Transcript q,weight p u)=1 := by
  unfold weight
  rw [←Fintype.prod_sum (fun (_ : Fin q) (b : Bool)=>chance p b)]
  simp [Fintype.sum_bool,chance]

theorem optimal_rate (a : Probability) (p : ℝ) (q : ℕ) :
    probability (fromResponse (chooseHit (q:=q) a)) (qubit p)=1-(1-p)^q*(1-a.val) := by
  rw [probability_eq]
  have diag (u : Transcript q) : (response (fromResponse (chooseHit a)) u).val=(chooseHit a u).val := by
    simp [response,fromResponse]
  have part (u : Transcript q) : weight p u*(chooseHit a u).val=weight p u-
      (if u=allQuiet q then weight p (allQuiet q)*(1-a.val) else 0) := by
    by_cases eq : u=allQuiet q
    · simp [chooseHit,eq]; ring
    · simp [chooseHit,eq]
  simp_rw [diag,part]
  rw [Finset.sum_sub_distrib,normalized]
  simp [weight,chance,allQuiet]

theorem feasible_iff (q : ℕ) (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) :
    (∃E : Effect (Transcript q),probability E (qubit 0)≤1/3 ∧ 2/3≤probability E (qubit p)) ↔ (1-p)^q≤1/2 := by
  constructor
  · rintro ⟨E,quiet_ok,yes_ok⟩
    obtain ⟨t,same⟩:=classical_equivalent E
    exact t.miss_probability_bound hp (by rwa [same]) (by rwa [same])
  · intro enough
    let a : Probability := ⟨1/3,by norm_num [Set.mem_Icc]⟩
    refine ⟨fromResponse (chooseHit a),?_,?_⟩
    · rw [optimal_rate]; simp [a]
    · rw [optimal_rate]; dsimp only [a]; linarith

/-- The statement uses the actual full partial traces on both of the
equally long input files. -/
theorem physical_iff (y : Word) (q : ℕ) :
    (∃E : Effect (Transcript q),probability E (matrix (quiet y.length))≤1/3 ∧
      2/3≤probability E (matrix y)) ↔ (1-born y)^q≤1/2 := by
  rw [quiet_state,matrix_eq y]
  exact feasible_iff q (born y) (VerifierMaskPhysicalWindow.physical_rate y)

private theorem small_rate : born (pad [false])=3/8 := by
  have emptyCode : BinarySATRaw.code []=[false] := rfl
  have count:=VerifierMaskHornPaddingMass.empty_exact ([]:Word) 0
  have pc:=VerifierMaskHornRepeat.pad_code []
  rw [emptyCode] at pc
  change pad [false]=BinarySATRaw.code (List.replicate 1 (VerifierMaskHornPadding.block ([]:Word))++[]) at pc
  rw [List.append_nil] at pc
  have via : Nat.card (VerifierProjectionLine.Fiber (pad [false]) true)=6 := by rw [pc]; exact count
  have sites:=VerifierMaskHornRepeat.slots_pad [false]
  change h (pad [false])=4 at sites
  rw [VerifierMaskSlotSuperposition.born_count,via,sites]
  norm_num

/-- The shortest satisfiable raw file is one zero bit. Its native image
has six accepting masks out of sixteen. One flag cannot reach both error
targets; two independent flags do. -/
theorem two_copies (q : ℕ) :
    (∃E : Effect (Transcript q),probability E (matrix (quiet (pad [false]).length))≤1/3 ∧
      2/3≤probability E (matrix (pad [false]))) ↔ 2≤q := by
  rw [physical_iff,small_rate]
  norm_num only [show (1:ℝ)-3/8=5/8 by norm_num]
  constructor
  · intro enough
    by_contra! short
    interval_cases q <;> norm_num at enough
  · intro enough
    have dec:=pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤5/8) (by norm_num : (5/8:ℝ)≤1) enough
    exact dec.trans (by norm_num)

end
end PhysicalPnp.VerifierMaskFlagMeasurement
