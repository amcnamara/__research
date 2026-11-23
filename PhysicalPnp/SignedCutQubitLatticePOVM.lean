import PhysicalPnp.SignedCutQubitLattice
import PhysicalPnp.FlaggedQubitPOVM

/-! The routed labels index five preparations of a four-dimensional quantum
system. Exact local pair optima use separately chosen projective measurements.
A common finite POVM has a sharp minimax loss even on the unit bonds alone. -/
namespace PhysicalPnp.SignedCutQubitLatticePOVM

open SignedCutQubitLattice (Site UnitBond graph physicalReference label distance targetTable)
open SignedCutQubitCommon (delta)
open FlaggedQubitPOVM (POVM)

noncomputable section

def preparation (a : Site) := FlaggedQubitPOVM.preparation (label a)

theorem density (a : Site) : FlaggedQubitComplex.IsDensity (preparation a) := FlaggedQubitPOVM.density _

def binary (E : FlaggedQubitComplex.Measurement) (a : Site) := FlaggedQubitComplex.born E.op (preparation a)

theorem binary_eq (E : FlaggedQubitComplex.Measurement) (a : Site) :
    binary E a = SignedCutQubitLattice.reading (FlaggedQubitComplex.toAffine E) a := by
  unfold binary preparation SignedCutQubitLattice.reading
  cases label a with
  | inl f => exact FlaggedQubitComplex.born_hub E _
  | inr i => exact FlaggedQubitComplex.born_rim E _

def projectiveTest (a b : Site) :=
  FlaggedQubitComplex.realize (SignedCutQubitLattice.pairTest (label a) (label b))

theorem projective (a b : Site) : FlaggedQubitComplex.Projective (projectiveTest a b) := by
  unfold projectiveTest SignedCutQubitLattice.pairTest
  cases SignedCutQubitLattice.pair (label a) (label b) with
  | none => exact FlaggedQubitComplex.flag_projective
  | some e =>
    rcases e with ⟨f,i⟩|(_|i)
    · exact FlaggedQubitComplex.flag_projective
    · exact FlaggedQubitComplex.flag_projective
    · exact FlaggedQubitComplex.polar_projective _ (SignedCutQubitSpindle.axis_unit i)

theorem attained (a b : Site) : |binary (projectiveTest a b) a - binary (projectiveTest a b) b| = targetTable a b := by
  simp only [binary_eq, projectiveTest, FlaggedQubitComplex.roundtrip]
  exact SignedCutQubitLattice.attained_pair _ _

theorem maximum (E : FlaggedQubitComplex.Measurement) (a b : Site) :
    |binary E a - binary E b| ≤ targetTable a b := by
  simp only [binary_eq]
  exact SignedCutQubitLattice.upper_pair _ _ _

variable {A : Type*} [Fintype A]

def law (P : POVM A) (a : Site) (o : A) := FlaggedQubitPOVM.law P (label a) o

theorem born_trace (P : POVM A) (a : Site) (o : A) :
    (P.op o * preparation a).trace = ((law P a o : ℝ) : ℂ) := FlaggedQubitPOVM.trace_law _ _ _

theorem normalized (P : POVM A) (a : Site) : (∀ o, 0 ≤ law P a o) ∧ ∑ o, law P a o = 1 :=
  FlaggedQubitPOVM.normalized _ _

def tv (P : POVM A) (a b : Site) := (∑ o, |law P a o - law P b o|)/2

theorem from_pair (P : POVM A) (a b : Site) : tv P a b =
    (SignedCutQubitLattice.pair (label a) (label b)).elim 0 (FlaggedQubitPOVM.tv P) := by
  cases h : SignedCutQubitLattice.pair (label a) (label b) with
  | none =>
    have eq := (SignedCutQubitLattice.pair_none _ _).1 h
    simp [tv, law, eq]
  | some e =>
    rcases SignedCutQubitLattice.pair_ends _ _ _ h with ⟨ha,hb⟩|⟨ha,hb⟩
    · simp [tv, law, ha, hb, FlaggedQubitPOVM.tv]
    · simp only [tv, law, ha, hb, FlaggedQubitPOVM.tv, Option.elim_some]
      congr 1
      apply Finset.sum_congr rfl
      intro _ _
      exact abs_sub_comm _ _

theorem tv_upper (P : POVM A) (a b : Site) : tv P a b ≤ targetTable a b := by
  rw [from_pair, targetTable, distance]
  cases SignedCutQubitLattice.pair (label a) (label b) with
  | none => exact le_rfl
  | some e => exact FlaggedQubitPOVM.tv_upper P e

theorem tv_attained (a b : Site) : ∃ P : POVM (Bool × Bool), tv P a b = targetTable a b := by
  cases h : SignedCutQubitLattice.pair (label a) (label b) with
  | none => exact ⟨FlaggedQubitPOVM.optimal, by rw [from_pair, targetTable, distance, h]; rfl⟩
  | some e =>
    obtain ⟨P, hit⟩ := FlaggedQubitPOVM.independently_attained e
    exact ⟨P, by simpa only [from_pair, targetTable, distance, h, Option.elim_some] using hit⟩

theorem common_nonnegative (P : POVM A) : 0 ≤ SignedCutPairRouting.score graph physicalReference (tv P) := by
  have each (o : A) := SignedCutQubitLattice.scalar_nonnegative (fun v => law P v o) (by
    intro v
    obtain ⟨pos, norm⟩ := normalized P v
    exact ⟨pos _, (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ o)).trans_eq norm⟩)
  have sum := Finset.sum_nonneg (s := Finset.univ) (fun o _ => each o)
  unfold SignedCutPairRouting.score at sum ⊢
  unfold tv
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  exact div_nonneg sum (by norm_num)

private theorem error_transfer (P : POVM A) {ε : ℝ} (positive : 0 ≤ ε)
    (fit : ∀ r, |SignedCutQubitSpindle.target r - FlaggedQubitPOVM.tv P r| ≤ ε) (a b : Site) :
    |targetTable a b - tv P a b| ≤ ε := by
  rw [from_pair, targetTable, distance]
  cases h : SignedCutQubitLattice.pair (label a) (label b) with
  | none => simpa using positive
  | some r => exact fit r

theorem optimal_error (a b : Site) : |targetTable a b - tv FlaggedQubitPOVM.optimal a b| ≤ delta := by
  apply error_transfer _ _ FlaggedQubitPOVM.optimal_error
  linarith only [SignedCutQubitCommon.delta_range.1]

/-- Only the physically bonded endpoints are compared. All four-dimensional
POVMs with arbitrary finite outcome sets are covered by the threshold. -/
theorem feasible_iff (ε : ℝ) :
    (∃ n : ℕ, ∃ P : POVM (Fin n), ∀ b : UnitBond,
      |targetTable (graph.left b) (graph.right b) - tv P (graph.left b) (graph.right b)| ≤ ε) ↔ delta ≤ ε := by
  constructor
  · rintro ⟨n, P, all⟩
    apply (FlaggedQubitPOVM.feasible_iff ε).1
    refine ⟨n, P, fun r => ?_⟩
    obtain ⟨b, present⟩ := SignedCutQubitLattice.represented r
    have h := all b
    simpa only [from_pair, targetTable, distance, present, Option.elim_some] using h
  · intro bound
    obtain ⟨n, P, fit⟩ := (FlaggedQubitPOVM.feasible_iff ε).2 bound
    exact ⟨n, P, fun b => error_transfer P (by linarith only [bound, SignedCutQubitCommon.delta_range.1]) fit _ _⟩

end
end PhysicalPnp.SignedCutQubitLatticePOVM
