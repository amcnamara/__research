import PhysicalPnp.ClauseFrontierDefaultOrder
import PhysicalPnp.ClauseFrontierChainScale

/-! Positive dense-order files whose actual retained CNF lists exceed any
fixed polynomial in the input's raw bit length. -/
namespace PhysicalPnp.ClauseFrontier.DefaultOrder

open Std.Sat (CNF)

def witness (n : ℕ) : Fin (prepared n).names.length→Bool :=
  ClauseOverlapLadder.witness (fun _ : Fin n=>false) (fun _=>false) ∘ (chart n).symm

theorem witness_accepts {n : ℕ} (positive : 0<n) :
    (prepared n).formula.eval (witness n)=true := by
  rw [prepared_eval]
  simpa [witness,Function.comp_def,ProjectionRun.source] using
    ClauseOverlapLadder.witness_accepts positive (fun _ : Fin n=>false) (fun _=>false) rfl

theorem file_sat (n : ℕ) : HistoryCNF.BinarySAT (file n) ↔ 0<n := by
  obtain _ | n := n
  · rw [SpectralRawFormula.parse_sat,parsed]
    simp only [Option.some.injEq,exists_eq_left']
    simp [prepared_eval,ProjectionRun.source,ClauseOverlapLadder.zero_edges]
  · exact ⟨fun _ => Nat.zero_lt_succ n, fun _ =>
      (SpectralRawFormula.parse_sat _).mpr
        ⟨_,parsed (n+1),witness (n+1),witness_accepts (Nat.zero_lt_succ n)⟩⟩

private theorem source_rows (n : ℕ) : n+2≤(sourceWord n).length+1 := by
  have lower {v : ℕ} (F : CNF (Fin v)) : F.length≤(HistoryCNF.serialize F).length := by
    induction F with
    | nil => exact Nat.zero_le _
    | cons c F ih =>
      obtain ⟨p,h⟩ : ∃p : Word,HistoryCNF.serialize (c::F)=true::(p++HistoryCNF.serialize F) := ⟨_,rfl⟩
      simp only [h,List.length_cons,List.length_append]
      omega
  have enough := lower (ProjectionRun.source n)
  change (ProjectionRun.source n).length≤(sourceWord n).length at enough
  rw [ProjectionRun.source,ClauseOverlapLadder.clause_count] at enough
  omega

theorem source_comparison (n : ℕ) : (file n).length+1≤311*((sourceWord n).length+1)^2 := by
  have square := Nat.pow_le_pow_left (source_rows n) 2
  have raw := file_bound n
  have pos : 0<((sourceWord n).length+1)^2 := by positivity
  omega

/-- Every fixed polynomial is exceeded on all sufficiently large members
of a subsequence. The prefix is selected by the actual raw solver and its
stored clause and alternative headers are counted before slicing. -/
theorem executed_growth (C d : ℕ) :
    ∃k>0,∃start : ℕ,∀m≥start,∀cap : Option ℕ,
      C*((file (arity k m)).length+1)^d < headers (actual cap (arity k m)) := by
  obtain ⟨k,hk,start,large⟩ := chain_cover (C*311^d) (2*d)
  refine ⟨k,hk,start,?_⟩
  intro m hm cap
  let n := arity k m
  have word_length := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (source_comparison n) d)
  have scaled : C*(311*((sourceWord n).length+1)^2)^d =
      (C*311^d)*((sourceWord n).length+1)^(2*d) := by rw [mul_pow,pow_mul,Nat.mul_assoc]
  have lower := large m hm (publicList cap n) (public_exact cap n)
  apply ((word_length.trans_eq scaled).trans_lt lower).trans_le
  unfold headers
  rw [public_alternatives]
  simp only [List.length_flatten]
  exact Nat.add_le_add_left (public_rows cap n) _

end PhysicalPnp.ClauseFrontier.DefaultOrder
