import PhysicalPnp.ExplicitZeroCompiler
import PhysicalPnp.AnchoredWordSensor

/-! The decision-only description always fits into one flag, even under
fixed spatial and amplitude tolerances. The computation preparing that
flag remains the unrestricted SAT question. -/
namespace PhysicalPnp.ExplicitZeroTape

private def slot (b : Bool) : Fin (false :: [b]).length := ⟨1, by simp⟩

private theorem value (b : Bool) : (cells [b]).get (slot b) = b := by
  change (Vector.ofFn (false :: [b]).get)[1] = b
  simp

theorem resolution (w : Word) (y reading : ℝ) (position : |y-3/4| ≤ 1/32)
    (amplitude : |reading-field (single w) y| ≤ 1) :
    (HistoryCNF.BinarySAT w → reading ≤ -1/2) ∧ (¬ HistoryCNF.BinarySAT w → 1/2 ≤ reading) := by
  let b := HistoryCNF.binarySATLanguage w
  have mid : AnchoredWord.Sensor.center (slot b) = 3/4 := by norm_num [AnchoredWord.Sensor.center,slot]
  have loc : |y-AnchoredWord.Sensor.center (slot b)| ≤ 1/(16*((false :: [b]).length:ℝ)) := by
    rw [mid]
    convert position using 1
    norm_num
  have h := AnchoredWord.Sensor.probe (cells [b]) (slot b) y reading loc amplitude
  rw [value] at h
  exact ⟨fun sat => h.1 ((HistoryCNF.binarySATLanguage_correct w).mpr sat),
    fun unsat => h.2 (Bool.eq_false_iff.mpr fun pos => unsat ((HistoryCNF.binarySATLanguage_correct w).mp pos))⟩

theorem slope (w : Word) (x y : ℝ) :
    |field (single w) x-field (single w) y| ≤ 16*|x-y| := by
  let a := cells (single w)
  change |2*RobustWitness.Mesh.curve a ((2:ℝ)*x)-2*RobustWitness.Mesh.curve a ((2:ℝ)*y)| ≤ _
  have h := RobustWitness.Mesh.error a ((2:ℝ)*x) (2*y)
  rw [←mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h ⊢
  linarith

/-- Any static resource assigned to a finished description has a uniform
finite bound for this particular faithful map on all raw inputs. -/
theorem output_cost (cost : Word → ℕ) :
    Faithful single ∧ ∀ w, cost (single w) ≤ max (cost [false]) (cost [true]) := by
  refine ⟨single_geometry.2, fun w => ?_⟩
  cases bit : HistoryCNF.binarySATLanguage w <;> simp [single, bit]

end PhysicalPnp.ExplicitZeroTape
