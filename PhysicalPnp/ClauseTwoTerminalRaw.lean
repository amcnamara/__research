import PhysicalPnp.ClauseTwoTerminalCodec
import PhysicalPnp.ClauseSyndromeCut
import PhysicalPnp.ClauseMatchedPairsSyndromeReader
import PhysicalPnp.HistoryWriterReduction

/-! The standalone panel reader receives only four addresses per switch and
two terminals. Its successful tape recovers an accepted occurrence mask on
the original SAT spelling. -/
namespace PhysicalPnp.ClauseTwoTerminal

open ClauseSyndrome (Signal Choice)
open SpectralRawFormula (Packed)
open LocalReferenceSpin (Formula allOccurrences literalCount)
open scoped symmDiff

def Public.proper (P : Public) : Bool :=
  P.source != P.sink && P.switches.all (fun d=>d.left.src != d.left.dst && d.right.src != d.right.dst)

private theorem distinct_ends (a b : Fin r) (two : (edge a b).card=2) : a≠b := by
  rintro rfl
  simp [edge] at two

theorem published_proper (F : Formula n) : (publish F).proper=true := by
  obtain ⟨_,_,target,all⟩ := geometry F
  rw [←published_target] at target
  rw [←published_board] at all
  simp only [Public.proper,Bool.and_eq_true,bne_iff_ne,List.all_eq_true]
  refine ⟨distinct_ends _ _ target,?_⟩
  intro d hd
  have each := all d.sensor (List.mem_map_of_mem (f:=Contact.sensor) hd)
  exact ⟨distinct_ends _ _ each.1,distinct_ends _ _ each.2⟩

def machine (bs : Word) : Option (List Choice) := do
  let P ← Codec.parse bs
  if P.proper then ClauseSyndrome.Cut.solve P.board P.target else none

def verdict (bs : Word) : Bool := (machine bs).isSome

theorem machine_published (F : Formula n) :
    machine (Codec.encode (publish F))=ClauseSyndrome.Cut.solve (panel F) (demand F) := by
  simp [machine,Codec.roundtrip,published_proper,published_board,published_target]

theorem standalone (F : Formula n) :
    verdict (Codec.encode (publish F))=true ↔ ∃x,F.eval x=true := by
  rw [verdict,machine_published,ClauseSyndrome.Cut.complete,panel_iff]

/-- An empty physical word cannot even supply a register width. -/
def translate (v : Word) : Word :=
  match SpectralRawFormula.parse v with
  | none=>[]
  | some p=>Codec.encode (publish p.formula)

theorem translation (v : Word) : verdict (translate v)=true ↔ HistoryCNF.BinarySAT v := by
  rw [SpectralRawFormula.parse_sat]
  cases parsed : SpectralRawFormula.parse v with
  | none => simp [translate,parsed,verdict,machine,Codec.parse,Codec.getNumber]
  | some p => simp [translate,parsed,standalone]

theorem native_iff : InP (verdict ∘ translate) ↔ PEqualsNP := by
  have same : verdict ∘ translate=HistoryCNF.binarySATLanguage := by
    funext v
    exact Bool.eq_iff_iff.mpr ((translation v).trans (HistoryCNF.binarySATLanguage_correct v).symm)
  rw [same,HistoryWriter.Reduction.raw_sat_iff]

def read (v : Word) : Option Word := do
  let p ← SpectralRawFormula.parse v
  let ks ← machine (Codec.encode (publish p.formula))
  ClauseMatchedPairs.Syndrome.render v p (assignment p.formula ks)

theorem checked (v mask : Word) (out : read v=some mask) : BinarySATVerifier.accepts v mask=true := by
  obtain ⟨p,parsed,out⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨ks,hit,emit⟩ := Option.bind_eq_some_iff.mp out
  rw [machine_published] at hit
  have valid := ClauseMatchedPairs.Syndrome.mask_accepts v p parsed _ (original_model _ _ (ClauseSyndrome.Cut.sound _ _ _ hit))
  have eq : ClauseMatchedPairs.Syndrome.mask v p (assignment p.formula ks)=mask := Option.some.inj
    (by simpa [ClauseMatchedPairs.Syndrome.render,valid] using emit)
  exact eq ▸ valid

theorem read_complete (v : Word) : (read v).isSome=true ↔ HistoryCNF.BinarySAT v := by
  rw [←translation]
  cases parsed : SpectralRawFormula.parse v with
  | none => simp [read,parsed,translate,verdict,machine,Codec.parse,Codec.getNumber]
  | some p =>
    simp only [read,parsed,Option.bind_some,translate,verdict,machine_published]
    cases hit : ClauseSyndrome.Cut.solve (panel p.formula) (demand p.formula) with
    | none=>simp [hit]
    | some ks=>
      have valid := ClauseMatchedPairs.Syndrome.mask_accepts v p parsed _ (original_model _ _ (ClauseSyndrome.Cut.sound _ _ _ hit))
      simp [hit,ClauseMatchedPairs.Syndrome.render,valid]

theorem file_size (v : Word) : (translate v).length≤12*(v.length+1)^2 := by
  cases parsed : SpectralRawFormula.parse v with
  | none=>simp [translate,parsed]
  | some p=>
    let P:=publish p.formula
    have old := SpectralRawFormula.parse_budget v p parsed
    obtain ⟨slots,sites,_,_⟩ := geometry p.formula
    have sw : P.switches.length=(panel p.formula).length := by
      rw [←published_board]
      simp [P,Public.board]
    have r : P.width≤v.length+1 := by
      change Size _ _ _≤_
      unfold literalCount at sites
      omega
    have m : P.switches.length≤v.length := by rw [sw,slots]; unfold literalCount; omega
    have bound := Codec.size P
    have cap : 3*P.width+2+(4*P.width+1)*P.switches.length ≤
        3*(v.length+1)+2+(4*(v.length+1)+1)*v.length := by gcongr
    change (match SpectralRawFormula.parse v with | none=>[] | some p=>Codec.encode (publish p.formula)).length≤_
    rw [parsed]
    refine bound.trans (cap.trans ?_)
    nlinarith [Nat.zero_le (v.length*v.length)]

end PhysicalPnp.ClauseTwoTerminal
