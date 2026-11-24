import PhysicalPnp.FixedSearchCommonDescription

/-! Two six-bit yes files distinguish a shared predictor from separate
short descriptions. The numerical lower bound here comes from the public
program-table spelling, even though the logical problem is easy. -/
namespace PhysicalPnp.FixedSearch.ClockedDescription.Units

open Std.Sat
open private rank_upper from PhysicalPnp.FixedSearchClockedDescription
open private row slot from PhysicalPnp.SpectralRawFormula
open private emitFormula emitLiteral frame from PhysicalPnp.HistoryCNF

def form (b : Bool) : CNF (Fin 1) := [[(0,b)]]
def file (b : Bool) := HistoryCNF.serialize (form b)
def question (b : Bool) := HistoryCNF.serialize (pin (form b) 0 false)

private theorem unit_parse (b : Bool) : SpectralRawFormula.parse (file b)=
    some (⟨[0],form b⟩ : SpectralRawFormula.Packed) := by
  simp [file,SpectralRawFormula.parse,HistoryCNF.parse_serialize,form,CNF.relabel,CNF.Clause.relabel,
    SpectralRawFormula.pack,SpectralRawFormula.names,SpectralRawFormula.occurrences,row,slot]

private theorem file_length (b : Bool) : (file b).length=6 := by
  simp [file,form,HistoryCNF.serialize,CNF.relabel,CNF.Clause.relabel,emitFormula,emitLiteral,frame]

private theorem unit_trial (ask : Word → Bool) (b : Bool) :
    trial ask (file b) = if (!(ask (question b)))=b then some [b] else none := by
  rw [trial,unit_parse]
  have coords : List.finRange [0].length=[(0 : Fin 1)] := rfl
  cases b <;> simp only [Option.some_bind,coords,choose,List.map_cons,List.map_nil]
  all_goals cases h : ask (question _) <;> simp [question,form,assignment,CNF.eval,CNF.Clause.eval] at * <;> assumption

/-- With fewer than 15 spelling bits, row zero has at most three
instructions. Four literals and their framing require at least 15 bits. -/
private theorem short_row (w : Word) (short : w.length<15) :
    (((Program.decode w)[0]?).getD []).length≤3 := by
  cases parsed : HistoryCNF.parse w with
  | none => simp [Program.decode,parsed]
  | some F =>
    obtain ⟨raw,rfl,rfl⟩ := (BinarySATRaw.parse_iff ..).mp parsed
    rw [SpectralRawFormula.code_length] at short
    cases raw with
    | nil => decide
    | cons first tail =>
      have room : first.length≤3 := by simp only [List.length_cons,List.map_cons,List.sum_cons] at short; omega
      simpa [Program.decode,BinarySATRaw.parse_code,BinarySATRaw.meaning] using room

private theorem no_instruction (tab : Program.Table) (small : ((tab[0]?).getD []).length≤3)
    (rest : Word) (u : ℕ) : Program.answer tab u (true::rest)=false := by
  have first : (Program.run tab (true::rest) 1).pc=0 := by
    change (Program.lookup tab 0 3).next=0
    simp [Program.lookup,List.getElem?_eq_none small,Program.fallback]
  have stopped (t : ℕ) : (Program.run tab (true::rest) (t+1)).pc=0 := by
    induction t with
    | zero => exact first
    | succ t ih => rw [Program.run]; simp [Program.step,ih]
  cases u with
  | zero => rfl
  | succ t => simp [Program.answer,stopped]

private theorem same_prediction (i u : ℕ) (small : i<32768) :
    Program.answer (catalog i) u (question false)=Program.answer (catalog i) u (question true) := by
  cases i with
  | zero =>
    rw [catalog,Program.answer,Program.answer,Program.native,Program.native]
    cases u with
    | zero => rfl
    | succ u =>
      have first (x : Word) : ((constant false).run ((constant false).initial x []) 1).control=.halt false := rfl
      rw [(constant false).halt_persists _ (show 1≤u+1 by omega) (first _),
          (constant false).halt_persists _ (show 1≤u+1 by omega) (first _)]
  | succ i =>
    cases i with
    | zero =>
      rw [catalog,Program.answer,Program.answer,Program.native,Program.native]
      cases u with
      | zero => rfl
      | succ u =>
        have first (x : Word) : ((constant true).run ((constant true).initial x []) 1).control=.halt true := rfl
        rw [(constant true).halt_persists _ (show 1≤u+1 by omega) (first _),
            (constant true).halt_persists _ (show 1≤u+1 by omega) (first _)]
    | succ j =>
      have low := OracleCantorCode.first_at_length (OracleCantorCode.unrank j)
      rw [OracleCantorCode.rank_unrank] at low
      have bound : (OracleCantorCode.unrank j).length<15 := by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
        exact low.trans_lt (show j+1<2^15 by omega)
      have smallTable := short_row _ bound
      exact (no_instruction _ smallTable _ u).trans (no_instruction _ smallTable _ u).symm

/-- Each unit has a checked description of at most two bits. Every
single description of at most 29 bits misses one of these two yes files. -/
theorem separate_and_common :
    (∀b : Bool,(file b).length=6 ∧ ∃c : Word,c.length≤2 ∧ decode c (file b)=some [b]) ∧
    (∀c : Word,c.length≤29 → ∃b : Bool,HistoryCNF.BinarySAT (file b) ∧ decode c (file b)=none) := by
  constructor
  · intro b
    cases b
    · refine ⟨file_length _,[false,false],by decide,?_⟩
      have spell : code 1 1=[false,false] := by
        apply OracleCantorCode.index.injective
        change OracleCantorCode.rank (OracleCantorCode.unrank _)=_
        rw [OracleCantorCode.rank_unrank]; decide
      rw [←spell,read_code 1 1 le_rfl,unit_trial]
      have answer : Program.answer (catalog 1) 1 (question false)=true := by
        rw [catalog,Program.answer,Program.native]; rfl
      rw [answer]; rfl
    · refine ⟨file_length _,[],by decide,?_⟩
      have spell : code 0 0=[] := by
        apply OracleCantorCode.index.injective
        change OracleCantorCode.rank (OracleCantorCode.unrank _)=_
        rw [OracleCantorCode.rank_unrank]; decide
      rw [←spell,read_code 0 0 le_rfl,unit_trial,spell]; rfl
  · intro c short
    have both (b : Bool) : HistoryCNF.BinarySAT (file b) := by
      apply (HistoryCNF.serialize_sat_iff (form b)).mpr
      exact ⟨fun _=>b,by simp [form,CNF.eval,CNF.Clause.eval]⟩
    let i := (OracleCantorCode.rank c).unpair.1
    let u := (OracleCantorCode.rank c).unpair.2
    have fits : i<32768 := by
      have sq := Nat.max_sq_add_min_le_pair i u
      have lower : i^2≤(max i u)^2 := Nat.pow_le_pow_left (le_max_left ..) 2
      have same : Nat.pair i u=OracleCantorCode.rank c := Nat.pair_unpair _
      rw [same] at sq
      have upper := rank_upper c
      have cap := Nat.pow_le_pow_right (by decide : 0<2) (show c.length+1≤30 by omega)
      have bound : i^2<32768^2 := by omega
      exact lt_of_not_ge (fun high=>(Nat.not_lt.mpr (Nat.pow_le_pow_left high 2)) bound)
    by_cases listed : i≤u
    · let ask := Program.answer (catalog i) u
      have same := same_prediction i u fits
      cases h : ask (question false) with
      | false =>
        refine ⟨false,both false,?_⟩
        change (if i≤u then trial ask (file false) else none)=none
        rw [if_pos listed,unit_trial,h]; rfl
      | true =>
        have yes : ask (question true)=true := same.symm.trans h
        refine ⟨true,both true,?_⟩
        change (if i≤u then trial ask (file true) else none)=none
        rw [if_pos listed,unit_trial,yes]; rfl
    · exact ⟨false,both false,by change (if i≤u then _ else none)=none; rw [if_neg listed]⟩

end PhysicalPnp.FixedSearch.ClockedDescription.Units
