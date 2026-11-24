import PhysicalPnp.ClauseTwoTerminalConflictWork
import PhysicalPnp.ClauseTwoTerminalBoundaryPins

/-! The path-conflict solver runs on the four public addresses per switch.
Each successful setting writes a common physical pin word and, on the
translated original SAT instance, a checked occurrence mask. -/
namespace PhysicalPnp.ClauseTwoTerminal.Conflict

open ClauseSyndrome (Choice)

def physical (bs : Word) := (Codec.parse bs).bind solve

theorem on_record (P : Public) : physical (Codec.encode P)=solve P := by simp [physical,Codec.roundtrip]

def common (P : Public) := (solve P).map (List.map Pins.mark)

theorem common_sound (P : Public) (zs : List Pins.Row) (yes : common P=some zs) : Pins.Common P zs := by
  obtain ⟨ks,hit,rfl⟩:=Option.map_eq_some_iff.mp yes
  exact ⟨Option.isSome_iff_exists.mpr ⟨ks,(Pins.local_iff ..).mpr rfl⟩,
    by simpa only [Pins.flux_marked] using sound P ks hit⟩

theorem common_complete (P : Public) : (common P).isSome=true ↔ ∃zs,Pins.Common P zs := by
  rw [Pins.compatible,←complete]
  unfold common
  cases solve P <;> rfl

theorem translated (w : Word) : (physical (translate w)).isSome=true ↔ HistoryCNF.BinarySAT w := by
  rw [SpectralRawFormula.parse_sat]
  cases parsed:SpectralRawFormula.parse w with
  | none => simp [translate,parsed,physical,Codec.parse,Codec.getNumber]
  | some p => simp [translate,parsed,on_record,complete,published_iff]

def raw (w : Word) : Option Word := do
  let p ← SpectralRawFormula.parse w
  let ks ← physical (Codec.encode (publish p.formula))
  ClauseMatchedPairs.Syndrome.render w p (assignment p.formula ks)

theorem checked (w mask : Word) (hit : raw w=some mask) : BinarySATVerifier.accepts w mask=true := by
  obtain ⟨p,hp,more⟩:=Option.bind_eq_some_iff.mp hit
  obtain ⟨ks,ok,emit⟩:=Option.bind_eq_some_iff.mp more
  rw [on_record] at ok
  have native := sound (publish p.formula) ks ok
  rw [published_board,published_target] at native
  have pass := ClauseMatchedPairs.Syndrome.mask_accepts w p hp _ (original_model _ _ native)
  have same := Option.some.inj (show some (ClauseMatchedPairs.Syndrome.mask w p (assignment p.formula ks))=some mask by
    simpa [ClauseMatchedPairs.Syndrome.render,pass] using emit)
  exact same ▸ pass

theorem raw_complete (w : Word) : (raw w).isSome=true ↔ HistoryCNF.BinarySAT w := by
  rw [←translated]
  cases hp:SpectralRawFormula.parse w with
  | none => simp [raw,hp,translate,physical,Codec.parse,Codec.getNumber]
  | some p =>
    simp only [raw,hp,translate,Option.bind_some,on_record]
    cases ok:solve (publish p.formula) with
    | none => simp [ok]
    | some ks =>
      have native := sound (publish p.formula) ks ok
      rw [published_board,published_target] at native
      have pass := ClauseMatchedPairs.Syndrome.mask_accepts w p hp _ (original_model _ _ native)
      simp [ok,ClauseMatchedPairs.Syndrome.render,pass]

theorem native_iff : InP (fun w=>(raw w).isSome) ↔ PEqualsNP := by
  have same : (fun w=>(raw w).isSome)=HistoryCNF.binarySATLanguage := funext fun w=>
    Bool.eq_iff_iff.mpr ((raw_complete w).trans (HistoryCNF.binarySATLanguage_correct w).symm)
  rw [same]; exact HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.ClauseTwoTerminal.Conflict
