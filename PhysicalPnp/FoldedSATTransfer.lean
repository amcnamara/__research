import PhysicalPnp.FoldedSATResolution
import PhysicalPnp.HistoryWriterReduction
import PhysicalPnp.IncidenceBagColorSATMenuLimits

/-! Uniform decision and uniform spatial resolution are different costs
on the original SAT files. The geometric language has exactly the native
decision complexity of raw SAT. This particular representation defeats
every polynomial bound on its Lipschitz constant in the original length. -/

namespace PhysicalPnp.FoldedSAT

open CubeFaceZero
open IncidenceBag (Bits)
open IncidenceBag.Color.SAT.Menu

noncomputable def language : Language := fun w => by
  classical
  exact decide (Robust 1 (device (RobustWitness.load w).source))

theorem language_eq : language = HistoryCNF.binarySATLanguage := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp only [language,decide_eq_true_eq,raw,HistoryCNF.binarySATLanguage_correct]

theorem inP_iff : InP language ↔ PEqualsNP := by
  rw [language_eq,HistoryWriter.Reduction.raw_sat_iff]

private theorem names_file (s : Bits k) : (RobustWitness.load (file s)).names = k := by
  have got : SpectralRawFormula.parse (file s) =
      some (SpectralRawFormula.pack ((source s).relabel Fin.val)) := by
    simp [file,SpectralRawFormula.parse,HistoryCNF.parse_serialize]
  rw [RobustWitness.load,got]
  simpa only [List.length_range] using congrArg List.length (packed_names s)

/-- These are satisfiable input files of small, controlled bit length.
Even a formula-specific Lipschitz certificate for their folded scalar
signal cannot be bounded by one polynomial in file length. -/
theorem no_polynomial_slope (p : Polynomial ℕ) (start : ℕ) :
    ∃ k > start, ∀ s : Bits k, let w := file s; let F := (RobustWitness.load w).source
      HistoryCNF.BinarySAT w ∧ ¬∀ a b : RobustRibbon.Interval,
        |signal F a.val-signal F b.val| ≤ ((p.eval w.length : ℕ) : ℝ)*|a.val-b.val| := by
  let lengthPoly : Polynomial ℕ := 1+13*Polynomial.X+6*Polynomial.X^2
  obtain ⟨k,large,above⟩ := OraclePhysical.fresh_length (p.comp lengthPoly) start
  have beyond : p.eval (1+13*k+6*k^2) < 2^k := by simpa [lengthPoly,Polynomial.eval_comp] using above
  refine ⟨k,large,fun s => ⟨file_sat s,?_⟩⟩
  intro bound
  obtain ⟨model,yes⟩ := (RobustWitness.load_sat (file s)).mpr (file_sat s)
  have slope := slope_required _ model yes _ bound
  rw [names_file s] at slope
  have psmall := (MachineReduction.mono p ((file_length s).le.trans (Limits.bit_length k))).trans_lt beyond
  have dominated : (2:ℕ)^k ≤ 4^k := Nat.pow_le_pow_left (by decide) _
  have limit : ↑(p.eval (file s).length) < (4:ℝ)^k := by exact_mod_cast psmall.trans_le dominated
  have pos : 0 < (4:ℝ)^k := by positivity
  linarith

end PhysicalPnp.FoldedSAT
