import PhysicalPnp.HistoryWriterLogicalLoader

/-! Correctness for the actual serialized file, including witness flags,
the full centered initial tape, transition clauses, and origin readout. -/
namespace PhysicalPnp.HistoryWriter.Logical

open Std.Sat LocalCNF HistoryCNF
open private eval_boundary named_spec sat_relabel top from PhysicalPnp.HistoryCNF

private theorem boundary_iff (k w d : ℕ) (a : Word → Bool) :
    CNF.eval a (boundary w)=true ↔ (HistoryCNF.boundary k w d).eval (a ∘ spell)=true := by
  rw [boundary,LocalCNF.eval_each,eval_boundary]
  constructor
  · intro allRows j hj hnext
    have edge := allRows ⟨j+1,hj⟩
    change a (Tuple.field (j+1+1) []) = true at hnext
    change a (flags j) = true
    simpa [hnext,flags] using edge
  · intro down i
    by_cases zero : i.val=0
    · simp [zero]
    · let j := i.val-1
      have hj : j+1=i.val := by dsimp [j]; omega
      have edge := down j (by rw [hj]; exact i.isLt)
      change a (flags (j+1))=true → a (flags j)=true at edge
      rw [hj] at edge
      cases b : a (flags i.val) with
      | false => simp [zero,b]
      | true =>
        have yes := edge b
        rw [flags,hj] at yes
        simp [zero,b,yes]

private theorem outputs_iff (D : LocalDevice) (e : D.State ≃ Fin k) (d w : ℕ) (a : Word → Bool) :
    CNF.eval a (outputs D e d)=true ↔
      (LocalCNF.outputPins e D.read d).eval ((a ∘ spell) ∘ (cell (w:=w)))=true := by
  simp only [outputs,LocalCNF.outputPins,LocalCNF.eval_each]
  apply forall_congr'
  intro q
  cases D.read (e.symm q) <;> rfl

theorem assignment_iff (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d z : ℕ)
    (width : d=x.length+w+z) (a : Word → Bool) :
    CNF.eval a (raw D e x w d z)=true ↔ (named D e x w d).eval (a ∘ spell)=true := by
  have step :
      CNF.eval a (Tuple.formula e D.tick d)=true ↔
        (LocalCNF.transitions e D.tick d).eval ((a ∘ spell) ∘ (cell (w:=w)))=true := by
    rw [Tuple.formula,CNF.eval_relabel]
    rfl
  have initial := loader_iff D e x w d z width a
  have finish := outputs_iff D e d w a
  have edge := boundary_iff k w d a
  simp only [raw,CNF.eval_append,Bool.and_eq_true,named_spec]
  tauto

/-- The parser may assign values to every natural number. Injectivity of the
actual numeric names lets every finite tableau assignment extend to such a
valuation, including at unused names. -/
theorem sat_iff (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d z : ℕ)
    (width : d=x.length+w+z) : HistoryCNF.BinarySAT (file D e x w d z) ↔
      ∃ u, (encode D e x w d).eval u=true := by
  classical
  rw [file_iff,encode,sat_relabel]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a ∘ address,(assignment_iff D e x w d z width (a ∘ Tuple.number)).mp ha⟩
  · rintro ⟨u,hu⟩
    let a := Function.extend (@address k w d) u fun _ => false
    have recovers : a ∘ address = u :=
      funext fun i => (address_injective k w d).extend_apply u (fun _ => false) i
    refine ⟨a,(assignment_iff D e x w d z width (a ∘ Tuple.number)).mpr ?_⟩
    change (named D e x w d).eval (a ∘ address)=true
    rwa [recovers]

end PhysicalPnp.HistoryWriter.Logical
