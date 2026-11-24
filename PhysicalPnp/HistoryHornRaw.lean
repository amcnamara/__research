import PhysicalPnp.HistoryHornSolver
import PhysicalPnp.SpectralRawFormula

/-! A reader for the public SAT bytes. Count every scan made at any Horn
leaf visited before the first satisfying assignment. Dense indices are
allocated only for names that really occur in the parsed formula. -/
namespace PhysicalPnp.HistoryWriter.Horn

open Std.Sat SpectralRawFormula
open private count_relabel from PhysicalPnp.HistoryWriterHorn

def visit : List (CNF (Fin n)) → Bool × ℕ
  | [] => (false,0)
  | G::rest =>
    let run := counted G (n+1) ∅
    if run.1.isSome then (true,run.2) else
      let later := visit rest
      (later.1,run.2+later.2)

private theorem visited (list : List (CNF (Fin n))) :
    (visit list).1 = list.any (fun G => (solveHorn G).isSome) ∧ (visit list).2 ≤ (n+1)*list.length := by
  induction list with
  | nil => exact ⟨rfl,by simp [visit]⟩
  | cons G rest ih =>
    have cap := scan_bound G (n+1) ∅
    simp only [visit,List.length_cons,Nat.mul_succ,List.any_cons,solveHorn,propagate]
    by_cases h : (counted G (n+1) ∅).1.isSome
    · simp [h]; omega
    · simp only [Bool.eq_false_iff.mpr h,Bool.false_eq_true,if_false,Bool.false_or]
      exact ⟨ih.1,by omega⟩

/-- Rejection of malformed public files incurs zero propagation scans. -/
def read (x : Word) : Bool × ℕ :=
  match SpectralRawFormula.parse x with
  | none => (false,0)
  | some p => visit (branches p.formula)

theorem read_correct (x : Word) : (read x).1 = HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,parse_sat]
  cases h : SpectralRawFormula.parse x with
  | none => simp [read,h]
  | some p =>
    simp only [read,h,Option.some.injEq,exists_eq_left']
    rw [(visited (branches p.formula)).1]
    exact decision _

private theorem dense_names (F : CNF ℕ) (width : widthFour F) : (pack F).names.length ≤ 4*F.length := by
  apply (List.dedup_sublist (occurrences F)).length_le.trans
  induction F with
  | nil => exact Nat.zero_le _
  | cons c F ih =>
    have inner := ih (fun q hq => width q (List.mem_cons_of_mem _ hq))
    have head := width c (by simp)
    simp only [occurrences,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.mul_succ] at inner ⊢
    omega

theorem scans_of_parse (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x = some F) (width : widthFour F) (k : ℕ)
    (few : 2^(exceptions F) ≤ (F.length+1)^k) :
    (read x).2 ≤ (4*F.length+1)*(F.length+1)^(2*k) := by
  let p := pack F
  have restore' : p.formula.relabel p.names.get = F := restore F
  have pw : widthFour p.formula := by
    simpa [widthFour,CNF.relabel,CNF.Clause.relabel] using (restore' ▸ width : widthFour (p.formula.relabel p.names.get))
  have count : exceptions p.formula = exceptions F := (count_relabel ..).symm.trans (congrArg exceptions restore')
  have size : p.formula.length = F.length := by simp [p,pack]
  have leaves := polynomial_leaves p.formula pw k (by simpa only [count,size] using few)
  have scans := (visited (branches p.formula)).2
  have small := dense_names F width
  simp only [read,SpectralRawFormula.parse,parsed,Option.map_some]
  exact scans.trans (Nat.mul_le_mul (Nat.succ_le_succ small) (size ▸ leaves))

end PhysicalPnp.HistoryWriter.Horn
