import PhysicalPnp.FixedSearchLightCone
import Mathlib.Data.List.FinRange

/-! A public family of uniquely satisfiable files. Repeated copies of one
tautology precede a unit clause for each coordinate. Dense renaming by the
actual raw parser preserves one common coordinate system across the family. -/
namespace PhysicalPnp.FixedSearch.Padded

open Std.Sat SpectralRawFormula
open private row slot from PhysicalPnp.SpectralRawFormula

def pad (t : ℕ) (a : Fin d) : CNF (Fin d) := List.replicate t [(a,true),(a,false)]
def units (v : Fin d → Bool) : CNF (Fin d) := (List.finRange d).map fun i => [(i,v i)]
def formula (t : ℕ) (a : Fin d) (v : Fin d → Bool) := pad t a ++ units v
def file (t : ℕ) (a : Fin d) (v : Fin d → Bool) := HistoryCNF.serialize (formula t a v)

theorem forced (t : ℕ) (a : Fin d) (v z : Fin d → Bool) :
    (formula t a v).eval z = true ↔ z = v := by
  have taut : CNF.Clause.eval z [(a,true),(a,false)] = true := by
    cases e : z a <;> simp [CNF.Clause.eval,e]
  have padYes : (pad t a).eval z = true := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change (CNF.Clause.eval z [(a,true),(a,false)] && (pad t a).eval z) = true
      simp [taut,ih]
  have all : (units v).eval z = true ↔ ∀ i, z i = v i := by
    simp [units,CNF.eval,CNF.Clause.eval]
  have both : (formula t a v).eval z = ((pad t a).eval z && (units v).eval z) := List.all_append
  rw [both,padYes,Bool.true_and,all,funext_iff]

theorem satisfiable (t : ℕ) (a : Fin d) (v : Fin d → Bool) : HistoryCNF.BinarySAT (file t a v) :=
  (HistoryCNF.serialize_sat_iff _).mpr ⟨v,(forced ..).mpr rfl⟩

private theorem occurrences_units (v : Fin d → Bool) :
    occurrences ((units v).relabel Fin.val) = List.range d := by
  simp [occurrences,units,CNF.relabel,CNF.Clause.relabel,List.flatMap_map,Function.comp_def,←List.map_eq_flatMap]

private theorem names_units (pre : CNF (Fin d)) (v : Fin d → Bool) :
    names ((pre++units v).relabel Fin.val) = List.range d := by
  have small : occurrences (pre.relabel Fin.val) ⊆ List.range d := by
    intro n hn
    obtain ⟨c,hc,hit⟩ := List.mem_flatMap.mp hn
    obtain ⟨c',_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hit
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    exact List.mem_range.mpr j.1.isLt
  have split : occurrences ((pre++units v).relabel Fin.val) =
      occurrences (pre.relabel Fin.val) ++ occurrences ((units v).relabel Fin.val) := by
    simp [occurrences,CNF.relabel,List.flatMap_append]
  rw [names,split,occurrences_units,List.Subset.dedup_append_right small,List.nodup_range.dedup]

def coordinate (i : Fin d) : Fin (List.range d).length := ⟨i.val,by simp⟩

private theorem slot_coordinate (i : Fin d) : slot (List.range d) i.val = some (coordinate i) := by
  have h : i.val < (List.range d).length := by simp
  have index := List.idxOf_getElem (List.nodup_range (n:=d)) i.val h
  simp only [List.getElem_range] at index
  simp [slot,index,h,coordinate]

def dense (F : CNF (Fin d)) := F.relabel coordinate

private theorem row_coordinate (c : CNF.Clause (Fin d)) :
    row (List.range d) (c.relabel Fin.val) = c.relabel coordinate := by
  induction c with
  | nil => rfl
  | cons l ls ih => simpa [row,CNF.Clause.relabel,slot_coordinate] using ih

theorem parsed_units (pre : CNF (Fin d)) (v : Fin d → Bool) :
    parse (HistoryCNF.serialize (pre++units v)) = some ⟨List.range d,dense (pre++units v)⟩ := by
  rw [parse,HistoryCNF.parse_serialize]
  apply congrArg some
  unfold pack
  dsimp only
  rw [names_units]
  apply congrArg (Packed.mk (List.range d))
  simp [dense,CNF.relabel,List.map_map,Function.comp_def,row_coordinate]

theorem parsed (t : ℕ) (a : Fin d) (v : Fin d → Bool) :
    parse (file t a v) = some ⟨List.range d,dense (formula t a v)⟩ :=
  parsed_units (pad t a) v

def bits (tab : Program.Table) (u t : ℕ) (a : Fin d) (v : Fin d → Bool) : Word :=
  (choose (Program.answer tab u) (dense (formula t a v)) (List.finRange (List.range d).length)).bits

theorem blind (tab : Program.Table) (u t : ℕ) (a : Fin d) (v w : Fin d → Bool) (short : u ≤ t) :
    bits tab u t a v = bits tab u t a w := by
  have shared : u ≤ (commonBits (dense (pad t a))).length := by
    apply le_trans _ (prefix_size _)
    simpa [dense,CNF.relabel,pad] using short
  simpa only [bits,formula,dense,CNF.relabel,List.map_append] using
    choices_suffix tab u (dense (pad t a)) (dense (units v)) (dense (units w)) _ shared

theorem trial_forces (tab : Program.Table) (u t : ℕ) (a : Fin d) (v : Fin d → Bool)
    (ok : (trial (Program.answer tab u) (file t a v)).isSome = true) :
    assignment (bits tab u t a v) ∘ coordinate = v := by
  rw [trial,parsed] at ok
  change (if (dense (formula t a v)).eval (assignment (bits tab u t a v))
    then some (bits tab u t a v) else none).isSome = true at ok
  split at ok
  next yes => exact (forced t a v _).mp (by simpa only [dense,CNF.eval_relabel] using yes)
  next => contradiction

end PhysicalPnp.FixedSearch.Padded
