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

end PhysicalPnp.SpectralRawFormula
