import PhysicalPnp.ClauseQuotientCoverWork
import PhysicalPnp.ClauseLinearWord

/-! Every off-diagonal equality experiment is negative on proper linear
3-CNFs. Thus the equality-augmented reader returns exactly the same actual
candidate as plain signed branching on an equivalent encoding of every
binary SAT input, including every permissible spelling. -/

namespace PhysicalPnp.ClauseQuotientCoverSearch

open LocalReferenceSpin (Formula)
open Std.Sat (CNF)
open ClauseLinearProbe (Proper Linear)
open ClauseEqualityQuotient (compile rep lift restoreReport)

theorem identity_labels (F : Formula n) (proper : Proper F) (linear : Linear F) : rep (ties F)=id := by
  have agree : ClauseEqualityQuotient.Agrees (ties F) (@id (Fin n)) := by
    intro i j pair
    by_contra h
    exact no_distinct_tie F proper linear i j h pair
  exact funext (ClauseEqualityQuotient.project _ id agree)

theorem linear_contract (F : Formula n) (proper : Proper F) (linear : Linear F) : contract F=F := by
  change F.relabel (rep (ties F))=F
  rw [identity_labels F proper linear,CNF.relabel_id]

theorem same_candidate (k : ℕ) (F : Formula n) (proper : Proper F) (linear : Linear F) :
    run k F=ClauseCoverSearch.run k F := by
  have restored (v : Vector Bool n) : (restoreReport (compile (ties F)) v).value=v := by
    apply Vector.ext
    intro j hj
    have got := ClauseEqualityQuotient.restore_read (ties F) v ⟨j,hj⟩
    rw [ClauseEqualityQuotient.lift_apply,identity_labels F proper linear] at got
    exact got
  change (ClauseCoverSearch.run k (contract F)).map _=_
  rw [linear_contract F proper linear]
  cases ClauseCoverSearch.run k F <;> simp only [restored] <;> rfl

theorem same_raw (k : ℕ) (w : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse w=some F)
    (proper : Proper F) (linear : Linear F) : search k w=ClauseCoverSearch.search k w := by
  obtain ⟨p,q⟩ := (ClauseLinearProbe.packed_shape F).mpr ⟨proper,linear⟩
  simp [search,ClauseCoverSearch.search,ClauseCoverSearch.load,SpectralRawFormula.parse,parsed,same_candidate k _ p q]

theorem arbitrary_word (k : ℕ) (w : Word) :
    search k (ClauseLinearWord.file w)=ClauseCoverSearch.search k (ClauseLinearWord.file w) ∧
    (HistoryCNF.BinarySAT (ClauseLinearWord.file w) ↔ HistoryCNF.BinarySAT w) := by
  obtain ⟨p,q⟩ := (ClauseLinearProbe.shape_rename Fin.valEmbedding (ClauseLinearWord.diagram w)).mpr
    ⟨ClauseLinearWord.proper w,ClauseLinearWord.linear w⟩
  refine ⟨?_,ClauseLinearWord.equivalent w⟩
  exact same_raw k _ _ (HistoryCNF.parse_serialize _) p q

end PhysicalPnp.ClauseQuotientCoverSearch
