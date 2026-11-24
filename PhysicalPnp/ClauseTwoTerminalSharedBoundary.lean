import PhysicalPnp.ClauseTwoTerminalBoundaryPins
import PhysicalPnp.ClauseTwoTerminalTicket

/-! Two individually testable fragments on the emitted SAT records. The
common-boundary existence problem has the ordinary raw SAT verdict. -/
namespace PhysicalPnp.ClauseTwoTerminal.Pins

open ClauseSyndrome (Choice)
open private size_read from PhysicalPnp.ClauseTwoTerminalTicket

def Shared (file : Word) :=
  ∃P,Codec.parse file=some P ∧ P.proper=true ∧ ∃zs,Common P zs

theorem shared_file (file : Word) : Shared file ↔ verdict file=true := by
  cases parsed : Codec.parse file with
  | none=>simp [Shared,verdict,machine,parsed]
  | some P=>
    by_cases good : P.proper=true <;>
      simp [Shared,verdict,machine,parsed,good,compatible,ClauseSyndrome.Cut.complete]

theorem raw (w : Word) : Shared (translate w) ↔ HistoryCNF.BinarySAT w :=
  (shared_file _).trans (translation w)

theorem native (decider : Word→Bool) (recognizes : ∀w,decider w=true ↔ Shared (translate w)) :
    InP decider ↔ PEqualsNP := by
  have same : decider=HistoryCNF.binarySATLanguage := funext fun w=>
    Bool.eq_iff_iff.mpr (((recognizes w).trans (raw w)).trans (HistoryCNF.binarySATLanguage_correct w).symm)
  rw [same,HistoryWriter.Reduction.raw_sat_iff]

theorem original (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (zs : List Row) (hit : Common (publish p.formula) zs) :
    ∃ks,(localRead zs).value=some ks ∧ BinarySATVerifier.accepts w
      (ClauseMatchedPairs.Syndrome.mask w p (assignment p.formula ks))=true := by
  obtain ⟨ks,ok,ready⟩:=lift _ zs hit
  rw [published_board,published_target] at ready
  exact ⟨ks,ok,ClauseMatchedPairs.Syndrome.mask_accepts w p parsed _ (original_model _ _ ready)⟩

theorem width (P : Public) (zs : List Row) (hit : Common P zs) : zs.length=P.switches.length := by
  obtain ⟨ks,ok,ready⟩:=lift P zs hit
  have shape:=size_read _ _ _ ready
  simpa [Public.board,(local_iff ..).mp ok] using shape

theorem raw_width (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p) :
    4*(publish p.formula).switches.length≤4*w.length := by
  have board:=congrArg List.length (published_board p.formula)
  simp only [Public.board,List.length_map] at board
  have slots:=(geometry p.formula).1
  have room:=SpectralRawFormula.parse_budget w p parsed
  unfold LocalReferenceSpin.literalCount at *
  omega

theorem raw_size (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (zs : List Row) (hit : Common (publish p.formula) zs) : 4*zs.length≤4*w.length := by
  rw [width _ _ hit]
  exact raw_width w p parsed

private def code : Choice→Fin 3 | .off=>0 | .left=>1 | .right=>2
private def symbol : Fin 3→Choice := Fin.cases .off (Fin.cases .left (fun _=>.right))
@[simp] private theorem code_symbol (i : Fin 3) : code (symbol i)=i := by fin_cases i <;> rfl
@[simp] private theorem symbol_code (a : Choice) : symbol (code a)=a := by cases a <;> rfl

theorem local_bits (zs : List Row) : (localRead zs).value.isSome=true ↔ ∀z∈zs,(readRow z).isSome=true := by
  induction zs with
  | nil=>simp [localRead]
  | cons z zs ih=>
    cases h : readRow z with
    | none=>simp [localRead,h]
    | some a=>cases k : (localRead zs).value <;> simp_all [localRead]

def LocalWords (m : ℕ) := {z : Fin m→Row // (localRead (List.ofFn z)).value.isSome=true}

private theorem valid_at (z : Fin m→Row) :
    (localRead (List.ofFn z)).value.isSome=true ↔ ∀i,(readRow (z i)).isSome=true := by
  rw [local_bits]
  simp

def localWords (m : ℕ) : (Fin m→Fin 3) ≃ LocalWords m where
  toFun f:=⟨fun i=>mark (symbol (f i)),(valid_at _).mpr (by simp)⟩
  invFun z i:=code ((readRow (z.val i)).getD .off)
  left_inv f:=by funext i; simp
  right_inv z:=by
    apply Subtype.ext
    funext i
    obtain ⟨a,ok⟩:=Option.isSome_iff_exists.mp ((valid_at _).mp z.property i)
    simp [ok,(marked (z.val i) a).mp ok]

theorem local_count (m : ℕ) : Nat.card (LocalWords m)=3^m := by
  rw [←Nat.card_congr (localWords m),Nat.card_eq_fintype_card]
  simp

end PhysicalPnp.ClauseTwoTerminal.Pins
