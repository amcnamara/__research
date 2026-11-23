import PhysicalPnp.ClauseAffineScopeLimit
import PhysicalPnp.ClauseOccurrencePadding
import PhysicalPnp.ClauseParityFixedInput

/-! Map every raw binary SAT file to an equivalent diagram on which all
projection rounds are stationary and the canonical assignment always fails.
Size includes every clone, ordinary clause, literal and serialized address. -/

namespace PhysicalPnp.ClauseAffineBlindSource

open LocalReferenceSpin (Formula)
open ClauseOccurrenceCycle (encode source sites)
open ClauseOccurrencePadding (pad three)
open ClauseParityFixedInput (board spinCount clauses)

def triples (w : Word) := pad (board w)
def diagram (w : Word) := encode (triples w) (three (board w))
def file (w : Word) := HistoryCNF.serialize (diagram w)

theorem equivalent (w : Word) : HistoryCNF.BinarySAT (file w) ↔ HistoryCNF.BinarySAT w := by
  rw [file,HistoryCNF.serialize_sat_iff,diagram,ClauseOccurrenceCycle.encode_sat,triples,
    ClauseOccurrencePadding.model_iff _ (ClauseParityFixedInput.board_width w),←ClauseParityFixedInput.sat_iff]

theorem bad_zero (w : Word) : (diagram w).eval (fun _=>false)=false :=
  (ClauseOccurrenceCycle.encode_constant (triples w) (three (board w)) false).trans
    (ClauseOccurrencePadding.zero_fails (board w))

theorem stalls (w : Word) (k : ℕ) :
    let bs := ClauseLocalBlocks.groups (diagram w)
    (ClauseAffineFilter.refineBlocks^[k]) bs=bs ∧
    ClauseLocalAffine.solve ((ClauseAffineFilter.refineBlocks^[k]) bs)=none := by
  obtain ⟨distinct,shape⟩ := ClauseOccurrenceCycle.encode_proper (triples w) (three (board w))
  have proper (c) (hc : c∈diagram w) := shape c hc
  have all := ClauseAffineScopeLimit.unrestricted (diagram w) distinct (fun c hc=>
    ⟨(proper c hc).1,by rcases (proper c hc).2 with h|h <;> omega⟩)
  have narrow := ClauseLocalBlocks.width_three (diagram w) (fun c hc=>by rcases (proper c hc).2 with h|h <;> omega)
  have fail : ClauseLocalAffine.validates (ClauseLocalBlocks.groups (diagram w)) (ParityBasis.zero _)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact Bool.noConfusion ((bad_zero w).symm.trans ((ClauseLocalBlocks.exact _ narrow _).mp
      ((ClauseLocalAffine.validates_iff ..).mp h)))
  exact ⟨ClauseAffineFixedPoint.every_round _ all k,by rw [ClauseAffineFixedPoint.verdict _ all k,fail]; rfl⟩

def tripleCount (size : ℕ) := clauses size+1
def variableCount (size : ℕ) := spinCount size+1+6*tripleCount size

theorem sizes (w : Word) :
    sites (spinCount w.length+1) (triples w).length=variableCount w.length ∧
    (diagram w).length=10*tripleCount w.length ∧
    ((diagram w).map List.length).sum=21*tripleCount w.length := by
  simpa [diagram,variableCount,tripleCount,triples,ClauseOccurrencePadding.length,ClauseParityFixedInput.board_length]
    using ClauseOccurrenceCycle.encode_resources (triples w) (three (board w))

theorem bit_length (w : Word) :
    (file w).length≤1+(2*variableCount w.length+3)*(31*tripleCount w.length) := by
  have records {n : ℕ} (F : Formula n) : LocalCNF.records F=F.length+(F.map List.length).sum := by
    induction F with
    | nil => rfl
    | cons c t ih => simp only [LocalCNF.records,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢; omega
  obtain ⟨sites_eq,cs,ls⟩ := sizes w
  have bound := HistoryCNF.serialize_length (diagram w)
  rw [records,cs,ls] at bound
  change (HistoryCNF.serialize (diagram w)).length≤_
  have addr : (sites (spinCount w.length+1) (triples w).length).size≤variableCount w.length := by
    rw [sites_eq]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  apply bound.trans
  gcongr
  omega

end PhysicalPnp.ClauseAffineBlindSource
