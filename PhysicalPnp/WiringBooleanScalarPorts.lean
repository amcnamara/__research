import PhysicalPnp.WiringBooleanScalarSharp
import PhysicalPnp.AnchoredPhaseField
import PhysicalPnp.WiringCurveFive

/-! A product experiment reads one compiled phase port on each of several
independently selected raw files. The scalar coefficient is evaluated on the
reported Boolean flags. Its vanishing is read by the trace of the existing
elliptic curve over the field with five elements. -/

namespace PhysicalPnp.WiringBooleanScalar

open MvPolynomial

/-- The curve at coefficient `c` has equation `y² = x³ + c²x + 1`. -/
def traceRead (f : Polynomial I) (flags : I → Bool) : ℤ :=
  WiringCurve.Five.trace (eval (fun i => bit (flags i)) f)

/-- The lower bound transfers to a device population when its port vectors
realize every Boolean word. -/
theorem realization_iff (flags : A → I → Bool) (onto : Function.Surjective flags)
    (f : Polynomial I) :
    (∀ a, traceRead f (flags a) = 0 ↔ ∀ i, flags a i = false) ↔ Isolates f := by
  constructor
  · intro calibrated s
    obtain ⟨a,rfl⟩ := onto s
    exact (WiringCurve.Five.zero_iff _).symm.trans (calibrated a)
  · intro isolated a
    exact (WiringCurve.Five.zero_iff _).trans (isolated (flags a))

theorem realization_budget (flags : A → Fin r → Bool) (onto : Function.Surjective flags) (d : ℕ) :
    (∃ f : Polynomial (Fin r),
        (∀ a, traceRead f (flags a) = 0 ↔ ∀ i, flags a i = false) ∧ f.totalDegree ≤ d) ↔ r ≤ 4*d := by
  simpa only [realization_iff flags onto] using degree_budget r d

namespace Ports

open AnchoredPhaseGrid

/-- Each coordinate owns a separate original raw word. -/
def files (k : ℕ) (s : I → Bool) (i : I) : Word := Pins.matched k (s i)

def Emits (ws : I → Word) (v : I → Bool) : Prop :=
  ∀ i, (Field.compile (ws i)).value = some [v i]

theorem emits_iff (k : ℕ) (s v : I → Bool) : Emits (files k s) v ↔ v = s := by
  constructor
  · intro obs
    funext i
    have same := (Field.matched k (s i)).symm.trans (obs i)
    simpa using same.symm
  · intro same i
    rw [same]
    exact Field.matched k (s i)

theorem verdict (k : ℕ) (s : I → Bool) (i : I) :
    HistoryCNF.BinarySAT (files k s i) ↔ s i = true := Pins.matched_sat k (s i)

/-- The independent flags still recover their intended values under the
position and readout tolerances of the single-file physical field. -/
theorem port_sign (k : ℕ) (s : I → Bool) (y reading : I → ℝ)
    (location : ∀ i, |y i-3/4| ≤ 1/32)
    (meter : ∀ i, |reading i-ExplicitZeroTape.field [s i] (y i)| ≤ 1) :
    ∀ i, reading i < 0 ↔ s i = true := by
  intro i
  obtain ⟨positive,negative⟩ := Field.port (files k s i) [s i]
    (Field.matched k (s i)) (y i) (reading i) (location i) (meter i)
  cases h : s i with
  | false =>
    have hn := negative (fun model_ => by simpa [h] using (verdict k s i).mp model_)
    simp only [Bool.false_eq_true, iff_false]
    linarith
  | true =>
    have hp := positive ((verdict k s i).mpr h)
    simp only [iff_true]
    linarith

/-- The point-count trace vanishes precisely when every input file reports NO. -/
def Calibrated (k : ℕ) (f : Polynomial I) : Prop :=
  ∀ (s v : I → Bool), Emits (files k s) v →
    (traceRead f v = 0 ↔ ∀ i, ¬HistoryCNF.BinarySAT (files k s i))

theorem calibrated_iff (k : ℕ) (f : Polynomial I) : Calibrated k f ↔ Isolates f := by
  have allNo (s : I → Bool) : (∀ i, ¬HistoryCNF.BinarySAT (files k s i)) ↔ ∀ i, s i = false := by
    simp only [verdict, Bool.not_eq_true]
  constructor
  · intro test s
    have ok := test s s ((emits_iff k s s).mpr rfl)
    exact (WiringCurve.Five.zero_iff _).symm.trans (ok.trans (allNo s))
  · intro iso s v obs
    rw [(emits_iff k s v).mp obs]
    exact (WiringCurve.Five.zero_iff _).trans ((iso s).trans (allNo s).symm)

theorem exact_budget (k r d : ℕ) :
    (∃ f : Polynomial (Fin r), Calibrated k f ∧ f.totalDegree ≤ d) ↔ r ≤ 4*d := by
  simpa only [calibrated_iff] using degree_budget r d

end Ports

end PhysicalPnp.WiringBooleanScalar
