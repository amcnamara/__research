import PhysicalPnp.ClauseLinearTwoProbe
import PhysicalPnp.ClauseLinearProbeRaw

/-! Scan all four signed settings of every unordered pair in an original CNF.
A true output reports that at least one *pair setting* is impossible. An
ill-formed binary word has no output. -/
namespace PhysicalPnp.ClauseLinearTwoProbe
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLinearProbe (Proper Linear)
open SpectralRawFormula (Packed pack)

abbrev Setting (n : ℕ) := Fin n × Bool

def test (F : Formula n) (p q : Setting n) :=
  if p.1<q.1 then impossible F p.1 p.2 q.1 q.2 else false

def anyExcluded (F : Formula n) :=
  let settings := ClausePairProbe.queries n
  settings.any (fun p=>settings.any (test F p))

private theorem setting_mem (p : Setting n) : p∈ClausePairProbe.queries n := by
  obtain ⟨i,a⟩ := p
  cases a <;> simp [ClausePairProbe.queries]

theorem any_iff (F : Formula n) : anyExcluded F=true ↔
    ∃(i : Fin n) (a : Bool) (j : Fin n) (b : Bool),i<j ∧ impossible F i a j b=true := by
  constructor
  · intro hit
    obtain ⟨p,_,inner⟩ := List.any_eq_true.mp hit
    obtain ⟨q,_,pass⟩ := List.any_eq_true.mp inner
    by_cases ordered : p.1<q.1
    · exact ⟨p.1,p.2,q.1,q.2,ordered,by simpa [test,ordered] using pass⟩
    · simp [test,ordered] at pass
  · rintro ⟨i,a,j,b,ordered,hit⟩
    apply List.any_eq_true.mpr
    exact ⟨(i,a),setting_mem _,List.any_eq_true.mpr ⟨(j,b),setting_mem _,by simpa [test,ordered]⟩⟩

theorem all_clear (F : Formula n) (proper : Proper F) (linear : Linear F) : anyExcluded F=false := by
  apply Bool.eq_false_iff.mpr
  intro excluded
  obtain ⟨i,a,j,b,hij,bad⟩ := (any_iff F).mp excluded
  rw [impossible_false F proper linear i a j b hij.ne] at bad
  contradiction

def raw (w : Word) : Option Bool := (SpectralRawFormula.parse w).map (fun p=>anyExcluded p.formula)

theorem malformed (w : Word) (bad : HistoryCNF.parse w=none) : raw w=none := by
  simp [raw,SpectralRawFormula.parse,bad]

theorem packed_clear (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p)
    (proper : Proper p.formula) (linear : Linear p.formula) : raw w=some false := by
  simp [raw,parsed,all_clear p.formula proper linear]

theorem raw_clear (w : Word) (F : CNF ℕ) (spelling : HistoryCNF.parse w=some F)
    (proper : Proper F) (linear : Linear F) : raw w=some false := by
  obtain ⟨hp,hl⟩ := (ClauseLinearProbe.packed_shape F).mpr ⟨proper,linear⟩
  exact packed_clear w (pack F) (by simp [SpectralRawFormula.parse,spelling]) hp hl

theorem presented_clear (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m)
    (view : ClauseLocalBlocks.Presentation e F G) (f : Fin m ↪ ℕ) (w : Word)
    (spelling : HistoryCNF.parse w=some (G.relabel f)) (proper : Proper F) (linear : Linear F) :
    raw w=some false := by
  obtain ⟨hp,hl⟩ := (ClauseLinearProbe.shape_rename f G).mpr ((ClauseLinearProbe.shape_presented e F G view).mpr ⟨proper,linear⟩)
  exact raw_clear w _ spelling hp hl

theorem serialized_clear (F : Formula n) (proper : Proper F) (linear : Linear F) :
    raw (HistoryCNF.serialize F)=some false := by
  obtain ⟨hp,hl⟩ := (ClauseLinearProbe.shape_rename Fin.valEmbedding F).mpr ⟨proper,linear⟩
  exact raw_clear _ _ (HistoryCNF.parse_serialize F) hp hl

end PhysicalPnp.ClauseLinearTwoProbe
