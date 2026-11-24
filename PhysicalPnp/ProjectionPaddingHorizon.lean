import PhysicalPnp.ProjectionPaddingCensus
import PhysicalPnp.ProjectionPaddingReaders

/-! A raw causal-distance control for the padding census. The two records
differ only in their last bit. One ends in the empty satisfiable formula and
the other in a malformed tail. -/
namespace PhysicalPnp.ProjectionPadding.Horizon

open ProjectionPaddingReaders (horizon reader read_eq machine)
open OracleCantorCode (unrank rank)
open private degree output fails firstHit appears persists from PhysicalPnp.ProjectionPaddingCensus

def rawLength (d : ℕ) := 9+2*3^d

theorem spelling (d : ℕ) (b : Bool) : record d [b]=header (3^d)++[b] := rfl

@[simp] theorem length_record (d : ℕ) (b : Bool) : (record d [b]).length=rawLength d := by
  rw [record_length]
  simp [rawLength]
  omega

@[simp] theorem verdict (d : ℕ) (b : Bool) : HistoryCNF.binarySATLanguage (record d [b])= !b := by
  rw [record,sat_prepend]
  cases b <;> decide +kernel

/-- The radius-one update at the origin cannot depend on any suffix that
begins strictly beyond the elapsed local time. -/
theorem common_prefix (D : LocalDevice) (p a b : Word) (t : ℕ) (early : t<p.length) :
    D.output (p++a) t=D.output (p++b) t := by
  apply congrArg D.read
  apply causal_cone
  intro j _ hi
  apply congrArg (D.load (decide (j=0)))
  by_cases neg : j<0
  · simp [layout,neg]
  · have valid : j.toNat<(p.map Mark.bit).length := by simp; omega
    simp only [layout,neg,if_false,List.map_append,List.append_assoc,List.map_nil,List.append_nil,
      List.getElem?_append_left valid]

theorem same_reply (i d : ℕ) (early : horizon i (rawLength d)<rawLength d-1) :
    reader i (record d [false])=reader i (record d [true]) := by
  rw [read_eq,read_eq,length_record,length_record,spelling,spelling]
  apply common_prefix
  rw [header_length]
  unfold rawLength at early ⊢
  omega

/-- Opposite raw SAT answers force an actual error on a named member of the pair. -/
theorem one_missed (i d : ℕ) (early : horizon i (rawLength d)<rawLength d-1) :
    reader i (record d [false])≠HistoryCNF.binarySATLanguage (record d [false]) ∨
    reader i (record d [true])≠HistoryCNF.binarySATLanguage (record d [true]) := by
  have same := same_reply i d early
  rw [verdict,verdict,←same]
  cases reader i (record d [false]) <;> decide

theorem required_horizon (i d : ℕ)
    (correct : ∀b : Bool,reader i (record d [b])=HistoryCNF.binarySATLanguage (record d [b])) :
    rawLength d-1≤horizon i (rawLength d) := by
  by_contra! early
  obtain bad|bad := one_missed i d early
  · exact bad (correct false)
  · exact bad (correct true)

/-- Codes 1 and 2 spell the one-bit sources. The bounded stage can also
test code zero first, and might already succeed there. -/
theorem next_found (bound stage prior : ℕ) (three : 3≤bound)
    (early : let d:=max (stage+1) prior.size
      horizon stage.unpair.1 (rawLength d)<rawLength d-1) :
    ∃x,Census.next? reader bound stage prior=some x := by
  let d := degree stage prior
  have miss := one_missed stage.unpair.1 d early
  have hit : ∃b : Bool,reader stage.unpair.1 (record d [b]) ≠ HistoryCNF.binarySATLanguage [b] := by
    rcases miss with no|no
    · exact ⟨false,by simpa only [record,sat_prepend] using no⟩
    · exact ⟨true,by simpa only [record,sat_prepend] using no⟩
  obtain ⟨b,wrong⟩ := hit
  have found : fails reader stage prior (rank [b])=true := by
    simpa only [fails,output,OracleCantorCode.unrank_rank,bne_iff_ne] using wrong
  obtain ⟨j,first⟩:=appears _ found
  have space : rank [b]+1≤3 := by cases b <;> decide
  exact ⟨output stage prior j,by simp [Census.next?,persists (space.trans three) first]⟩

end PhysicalPnp.ProjectionPadding.Horizon
