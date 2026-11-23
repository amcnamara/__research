import PhysicalPnp.WarmPatchObservationsBound
import PhysicalPnp.LastSymbolWarmPartition

/-! A reader may choose arbitrary supported reweightings of the patch spins
and read their entire configuration on every fresh equilibrium preparation.
Its branch may use private random bits as well as all previous outcomes. -/

namespace PhysicalPnp.WarmAdaptivePatches

open IsingPatchNetwork (Cable Patches)
open WarmPatchObservations (mean)

abbrev Chance := {q : ℚ // 0 ≤ q ∧ q ≤ 1}

structure Intervention (N : ℕ) where
  weight : Patches N → ℚ
  nonneg : ∀ a, 0 ≤ weight a
  support : ∃ a, 0 < weight a

inductive Test (N : ℕ) : ℕ → Type where
  | finish (t : ℕ) (p : Chance) : Test N t
  | read (action : Intervention N) (next : Patches N → Test N t) : Test N (t+1)
  | random (p : Chance) (left right : Test N t) : Test N t

def accept (neg : Cable N → Bool) : {t : ℕ} → Test N t → ℚ
  | _, .finish _ p => p.val
  | _, .read action next => mean neg action.weight (fun a => accept neg (next a))
  | _, .random p left right => p.val*accept neg left + (1-p.val)*accept neg right

theorem probability (neg : Cable N → Bool) (test : Test N t) :
    0 ≤ accept neg test ∧ accept neg test ≤ 1 := by
  induction test with
  | finish _ p => exact p.property
  | read action next ih => exact WarmPatchObservations.mean_mem neg _ _ action.nonneg action.support ih
  | random p left right ih jh =>
    dsimp only [accept]
    have pn := p.property.1
    have qn := sub_nonneg.mpr p.property.2
    refine ⟨add_nonneg (mul_nonneg pn ih.1) (mul_nonneg qn jh.1),?_⟩
    linarith only [mul_le_mul_of_nonneg_left ih.2 pn, mul_le_mul_of_nonneg_left jh.2 qn]

theorem advantage (positive : 0 < N) (neg alt : Cable N → Bool) (test : Test N t) :
    |accept neg test - accept alt test| ≤ 6*(t:ℚ)*(1/2:ℚ)^N := by
  induction test with
  | finish t p => simp only [accept,sub_self,abs_zero]; positivity
  | @read t action next ih =>
    let f := fun a => accept neg (next a)
    let g := fun a => accept alt (next a)
    have oneDraw := WarmPatchObservations.one_round positive neg alt action.weight f action.nonneg action.support
      (fun a => probability neg (next a))
    have rest := WarmPatchObservations.mean_lipschitz alt action.weight f g action.nonneg action.support _ ih
    change |mean neg _ f - mean alt _ g| ≤ _
    apply (abs_sub_le _ (mean alt action.weight f) _).trans
    have sum := add_le_add oneDraw rest
    push_cast
    linarith only [sum]
  | @random t p left right ih jh =>
    dsimp only [accept]
    have pn := p.property.1
    have qn := sub_nonneg.mpr p.property.2
    obtain ⟨il,iu⟩ := abs_le.mp ih
    obtain ⟨jl,ju⟩ := abs_le.mp jh
    apply abs_le.mpr
    constructor
    · linarith only [mul_le_mul_of_nonneg_left il pn, mul_le_mul_of_nonneg_left jl qn]
    · linarith only [mul_le_mul_of_nonneg_left iu pn, mul_le_mul_of_nonneg_left ju qn]

theorem trials_required (positive : 0 < N) (neg alt : Cable N → Bool) (test : Test N t)
    (yes : 2/3 ≤ accept neg test) (no : accept alt test ≤ 1/3) : 2^N ≤ 18*t := by
  have bound := advantage positive neg alt test
  have gap : (1:ℚ)/3 ≤ |accept neg test-accept alt test| :=
    (show 1/3 ≤ accept neg test-accept alt test by linarith only [yes,no]).trans (le_abs_self _)
  have lower := gap.trans bound
  rw [one_div_pow,mul_one_div, le_div_iff₀ (by positivity)] at lower
  exact_mod_cast (show (2:ℚ)^N ≤ 18*(t:ℚ) by linarith only [lower])

/-- Preserve every cable address when comparing two equal-size layouts. -/
def relabel {M N : ℕ} (eq : M=N) (signs : Cable M → Bool) : Cable N → Bool :=
  Eq.mp (congrArg (fun k => Cable k → Bool) eq) signs

open LastSymbolWarmPartition (F signs) in
def Feasible (n t : ℕ) : Prop :=
  ∃ test : Test (IsingTwoTrackVerifier.order (F true n)) t,
    accept (relabel (LastSymbolWarmPartition.same false n) (signs false n)) test ≤ 1/3 ∧
      2/3 ≤ accept (signs true n) test

open LastSymbolWarmPartition (F signs) in
theorem pair_cost (n t : ℕ) (works : Feasible n t) : 2^(640*(n+1)^2) ≤ 18*t := by
  obtain ⟨test,no,yes⟩ := works
  let N := IsingTwoTrackVerifier.order (F true n)
  have size : 640*(n+1)^2 ≤ N := LastSymbolWarmPartition.size true n
  have pos : 0 < N := (show 0 < 640*(n+1)^2 by positivity).trans_le size
  have need := trials_required (N:=N) pos (signs true n)
    (relabel (LastSymbolWarmPartition.same false n) (signs false n)) test yes no
  exact (Nat.pow_le_pow_right (by decide : 0<2) size).trans need

theorem hundred_bits (works : Feasible 99 t) : 2^6400000 ≤ 18*t := by
  have h := pair_cost 99 t works
  rwa [show 640 * (99+1)^2 = 6400000 by decide] at h

end PhysicalPnp.WarmAdaptivePatches
