import PhysicalPnp.PaddedOracleOrdinary
import PhysicalPnp.OraclePhysicalUntimed

/-! The stronger diagonal, which allows unlimited internal computation
between oracle reads, excludes ordinary total deciders for its unary slice
language even with no ordinary runtime bound. -/
namespace PhysicalPnp.OraclePhysical.Native

/-- On arbitrarily long inputs each particular ordinary machine either
fails to halt or returns the wrong existential answer. The same sparse
memory has a relative verifier which reads one addressed bit. -/
theorem no_ordinary_total_decider :
    ∃ a : Oracle, Sparse a ∧ InNP a (language a) ∧
      ∀ (M : PhysicalPnp.Machine) (lower : ℕ), ∃ n > lower, ∀ t,
        (M.run (M.initial (unary n) []) t).control ≠ .halt (language a (unary n)) := by
  obtain ⟨a,sparse,_,np,hard⟩ := fixed_sparse_memory
  refine ⟨a,sparse,np,fun M lower => ?_⟩
  obtain ⟨n,large,need⟩ := hard (PaddedOracle.silent M) 0 lower
  refine ⟨n,large,fun t stops => ?_⟩
  have stopped := (PaddedOracle.silent_control M a (unary n) [] t).trans stops
  have impossible := need t stopped
  rw [PaddedOracle.no_reads] at impossible
  simp [UniqueProbeTranscript.Tree.cost,UniqueProbeTranscript.Tree.trace] at impossible

end PhysicalPnp.OraclePhysical.Native
