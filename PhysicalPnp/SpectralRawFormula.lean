import PhysicalPnp.BinarySATRaw
import PhysicalPnp.EqualityChainCutEnergy
import PhysicalPnp.HotReadout
import Mathlib.Data.List.Dedup

/-! Parse the public binary SAT syntax, then allocate one dense coordinate
per distinct numeric name that occurs. Equal names with different binary
spellings share their coordinate. Empty clauses and the empty formula require
no dummy variables. -/
namespace PhysicalPnp.SpectralRawFormula

open Std.Sat
open private frame framed_bits_length from PhysicalPnp.HistoryCNF

structure Packed where
  names : List ℕ
  formula : CNF (Fin names.length)

def occurrences (F : CNF ℕ) : List ℕ := F.flatMap (fun c => c.map Prod.fst)
def names (F : CNF ℕ) : List ℕ := (occurrences F).dedup

private def slot (keys : List ℕ) (v : ℕ) : Option (Fin keys.length) :=
  let j := keys.idxOf v
  if h : j<keys.length then some ⟨j,h⟩ else none

private def row (keys : List ℕ) (c : CNF.Clause ℕ) : CNF.Clause (Fin keys.length) :=
  c.filterMap fun l => (slot keys l.1).map (fun j => (j,l.2))

def pack (F : CNF ℕ) : Packed :=
  let keys := names F
  ⟨keys,F.map (row keys)⟩

def parse (x : Word) : Option Packed := (HistoryCNF.parse x).map pack

theorem member (F : CNF ℕ) (c : CNF.Clause ℕ) (l : ℕ×Bool) (hc : c∈F) (hl : l∈c) :
    l.1∈names F := by
  apply List.mem_dedup.mpr
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

private theorem row_restore (keys : List ℕ) (c : CNF.Clause ℕ) (found : ∀ l∈c,l.1∈keys) :
    (row keys c).relabel keys.get=c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have hit := List.idxOf_lt_length_iff.mpr (found l (by simp))
    have tail := ih (fun x hx => found x (by simp [hx]))
    simp [row,CNF.Clause.relabel,slot,hit,List.idxOf_get] at tail ⊢
    exact tail

theorem restore (F : CNF ℕ) : (pack F).formula.relabel (pack F).names.get=F := by
  change (F.map (row (names F))).map (CNF.Clause.relabel (names F).get)=F
  rw [List.map_map]
  calc
    _ = F.map id := List.map_congr_left fun c hc => row_restore _ c (member F c · hc)
    _ = F := List.map_id F

def restrict (p : Packed) (a : ℕ → Bool) : Fin p.names.length → Bool := a ∘ p.names.get

def extend (p : Packed) (a : Fin p.names.length → Bool) : ℕ → Bool :=
  fun v => ((slot p.names v).map a).getD false

theorem restrict_extend (F : CNF ℕ) (a : Fin (pack F).names.length → Bool) :
    restrict (pack F) (extend (pack F) a)=a := by
  funext i
  have nd : (pack F).names.Nodup := List.nodup_dedup _
  have atI : (pack F).names.idxOf ((pack F).names[i.val])=i.val := by
    exact List.idxOf_getElem nd i.val i.isLt
  simp [restrict,extend,Function.comp_def,slot,atI,i.isLt]

private theorem relabel_energy (F : CNF α) (r : α→β) (a : β→Bool) :
    HotReadout.violations (F.relabel r) a=HotReadout.violations F (a ∘ r) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    cases hit : c.eval (a ∘ r) <;> simp [HotReadout.violations,CNF.relabel,hit] at ih ⊢ <;> exact ih

theorem restrict_energy (F : CNF ℕ) (a : ℕ → Bool) :
    EqualityChainCut.violations (pack F).formula (restrict (pack F) a)=HotReadout.violations F a := by
  change HotReadout.violations (pack F).formula (a ∘ (pack F).names.get)=_
  rw [←relabel_energy,restore]

theorem extend_energy (F : CNF ℕ) (a : Fin (pack F).names.length → Bool) :
    HotReadout.violations F (extend (pack F) a)=EqualityChainCut.violations (pack F).formula a := by
  rw [←restrict_energy,restrict_extend]

theorem levels_iff (F : CNF ℕ) (u : ℕ) :
    (∃ a,HotReadout.violations F a=u) ↔ ∃ s,EqualityChainCut.violations (pack F).formula s=u := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,(restrict_energy F a).trans h⟩
  · rintro ⟨s,h⟩
    exact ⟨_,(extend_energy F s).trans h⟩

theorem sat_iff (F : CNF ℕ) : (∃ a,F.eval a=true) ↔ ∃ s,(pack F).formula.eval s=true := by
  simpa only [HotReadout.violations_zero] using (show (∃ a,HotReadout.violations F a=0) ↔
    ∃ s,HotReadout.violations (pack F).formula s=0 from levels_iff F 0)

theorem parse_sat (x : Word) : HistoryCNF.BinarySAT x ↔ ∃ p,parse x=some p ∧ ∃ s,p.formula.eval s=true := by
  unfold HistoryCNF.BinarySAT parse
  cases h : HistoryCNF.parse x with
  | none => simp
  | some F => simpa using sat_iff F

theorem exact_size (F : CNF ℕ) : (pack F).names.length=(occurrences F).toFinset.card :=
  (List.card_toFinset _).symm

theorem clause_shape (F : CNF ℕ) : (pack F).formula.map List.length=F.map List.length := by
  have sizes := congrArg (fun g : CNF ℕ => g.map List.length) (restore F)
  simpa [CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def] using sizes

theorem arity_le (F : CNF ℕ) : (pack F).names.length ≤ (F.map List.length).sum := by
  have h := (List.dedup_sublist (occurrences F)).length_le
  simpa [occurrences,names,pack,List.length_flatMap,Function.comp_def] using h

theorem parse_eq (x : Word) (p : Packed) :
    parse x=some p ↔ ∃ F,HistoryCNF.parse x=some F ∧ pack F=p := by
  simp [parse]

def digitCount (F : BinarySATRaw.Formula) :=
  (F.map (fun c => (c.map (fun l => l.1.length)).sum)).sum

private theorem clause_bits (c : List BinarySATRaw.Literal) :
    (BinarySATRaw.clauseCode c).length=1+3*c.length+2*(c.map (fun l => l.1.length)).sum := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    change (true::(BinarySATRaw.literalCode l++BinarySATRaw.clauseCode c)).length=_
    simp only [List.length_cons,List.length_append,List.map_cons,List.sum_cons,BinarySATRaw.literalCode,
      BinarySATRaw.digitsCode,framed_bits_length,ih]
    omega

/-- Cost of the original spelling. Redundant high zero digits still count
toward its bit length, although they do not create new variables. -/
theorem code_length (F : BinarySATRaw.Formula) :
    (BinarySATRaw.code F).length=1+2*F.length+3*(F.map List.length).sum+2*digitCount F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    change (true::(BinarySATRaw.clauseCode c++BinarySATRaw.code F)).length=_
    simp only [List.length_cons,List.length_append,List.map_cons,List.sum_cons,clause_bits,ih,digitCount]
    omega

theorem parse_budget (x : Word) (p : Packed) (h : parse x=some p) :
    p.names.length≤(p.formula.map List.length).sum ∧
    1+2*p.formula.length+3*(p.formula.map List.length).sum ≤ x.length := by
  obtain ⟨F,raw,rfl⟩ := (parse_eq ..).mp h
  rw [clause_shape]
  refine ⟨arity_le _,?_⟩
  obtain ⟨spelling,rfl,rfl⟩ := (BinarySATRaw.parse_iff ..).mp raw
  rw [code_length]
  simp [pack,BinarySATRaw.meaning,List.map_map,Function.comp_def]

theorem parameter_bounds (x : Word) (p : Packed) (h : parse x=some p) :
    p.names.length≤x.length ∧ p.formula.length≤x.length ∧ LocalCNF.records p.formula≤x.length := by
  have records (F : CNF (Fin p.names.length)) : LocalCNF.records F=F.length+(F.map List.length).sum := by
    induction F with
    | nil => rfl
    | cons c F ih => simp [LocalCNF.records] at ih ⊢; omega
  obtain ⟨names_bound,bits⟩ := parse_budget x p h
  rw [records]
  omega

private theorem entry_length (emit : α→Word) (xs : List α) (a : α) (ha : a∈xs) :
    (emit a).length ≤ (frame emit xs).length := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl|mem
    · simp only [frame,List.length_cons,List.length_append]
      omega
    · have := ih mem
      simp only [frame,List.length_cons,List.length_append]
      omega

private theorem numeral_bound (bits : Word) : bits.foldr Nat.bit 0<2^bits.length := by
  induction bits with
  | nil => decide
  | cons bit bits ih => cases bit <;> simp [Nat.bit,pow_succ] <;> omega

/-- Numeric names may be exponentially large. Their binary comparisons
have at most the input length in bits, including for noncanonical words. -/
theorem name_bound (x : Word) (p : Packed) (ok : parse x=some p) (v : ℕ) (hv : v∈p.names) :
    v<2^x.length := by
  obtain ⟨F,raw,rfl⟩ := (parse_eq ..).mp ok
  obtain ⟨spelling,rfl,rfl⟩ := (BinarySATRaw.parse_iff ..).mp raw
  change v∈(occurrences (BinarySATRaw.meaning spelling)).dedup at hv
  obtain ⟨row,memberRow,hit⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hv)
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp memberRow
  obtain ⟨li,memberLit,rfl⟩ := List.mem_map.mp hit
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp memberLit
  have digit := numeral_bound l.1
  have literal := entry_length BinarySATRaw.literalCode c l hl
  have clause := entry_length BinarySATRaw.clauseCode spelling c hc
  change (BinarySATRaw.literalCode l).length ≤ (BinarySATRaw.clauseCode c).length at literal
  change (BinarySATRaw.clauseCode c).length ≤ (BinarySATRaw.code spelling).length at clause
  simp only [BinarySATRaw.literalCode,List.length_cons,BinarySATRaw.digitsCode,framed_bits_length] at literal
  exact digit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- The same variable is spelled once with a redundant high zero. Both
occurrences share one coordinate even when the decoded number is huge. -/
theorem alias_example (digits : Word) : ∃ p,parse (BinarySATRaw.code
    [[(digits,true),(digits++[false],false)]])=some p ∧ p.names=[digits.foldr Nat.bit 0] := by
  refine ⟨_,by simp only [parse,BinarySATRaw.parse_code,Option.map_some]; rfl,?_⟩
  simp [pack,names,occurrences,BinarySATRaw.meaning,BinarySATRaw.value,List.foldr_append,Nat.bit]

end PhysicalPnp.SpectralRawFormula
