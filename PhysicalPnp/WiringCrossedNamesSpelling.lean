import PhysicalPnp.WiringCrossedNamesRead

/-! An explicit binary file writer. High zero digits in a raw variable name
can be retained without changing recognition or its scalar verdict. -/
namespace PhysicalPnp.WiringCrossedNames

open Std.Sat
open SharingCircle (Site rot)
open WiringCrossed (Program wires)

def numeral (pad v : ℕ) : Word := v.bits++List.replicate pad false

theorem numeral_value (pad v : ℕ) : (numeral pad v).foldr Nat.bit 0=v := by
  have zeros : (List.replicate pad false).foldr Nat.bit 0=0 := by
    induction pad with
    | zero=>rfl
    | succ k ih=>simp [List.replicate_succ,ih,Nat.bit]
  have restore (n : ℕ) : n.bits.foldr Nat.bit 0=n := by
    induction n using Nat.binaryRec' with
    | z=>simp
    | f b n h ih=>simp [Nat.bits_append_bit n b h,ih]
  simp [numeral,List.foldr_append,zeros,restore]

def spelling (pad : ℕ) (F : CNF ℕ) : BinarySATRaw.Formula :=
  F.map (List.map (fun lit=>(numeral pad lit.1,lit.2)))

theorem spelling_eq (pad : ℕ) (F : CNF ℕ) : BinarySATRaw.meaning (spelling pad F)=F := by
  simp [spelling,BinarySATRaw.meaning,List.map_map,Function.comp_def,BinarySATRaw.value,numeral_value]

def spellWith (pad : ℕ) (ps : Program k) (name : Site (12*k)→ℕ) : Word :=
  BinarySATRaw.code (spelling pad (WiringResidue.formula (layout ps name)))

def spell (ps : Program k) (name : Site (12*k)→ℕ) : Word := spellWith 0 ps name

theorem parse_spell (pad : ℕ) (ps : Program k) (name : Site (12*k)→ℕ) :
    HistoryCNF.parse (spellWith pad ps name)=some ((SharingCircle.formula (rot _) (wires ps)).relabel name) := by
  rw [spellWith,BinarySATRaw.parse_code,spelling_eq,layout_formula]

theorem recognize_spell (pad : ℕ) (ps : Program k) (name : Site (12*k)→ℕ) (inj : Function.Injective name) :
    recognize (spellWith pad ps name)=some ⟨k,packed ps name⟩ :=
  recognize_exact ps name inj _ (parse_spell pad ps name)

theorem spell_verdict (pad : ℕ) (ps : Program k) (name : Site (12*k)→ℕ) (inj : Function.Injective name) :
    (read (spellWith pad ps name)=some true ↔ HistoryCNF.BinarySAT (spellWith pad ps name)) ∧
    (read (spellWith pad ps name)=some false ↔ ¬HistoryCNF.BinarySAT (spellWith pad ps name)) :=
  read_verdict _ _ _ (recognize_spell pad ps name inj)

/-- A sparse, reordered numerical installation with every role still addressable. -/
def demoNames (k : ℕ) (v : Site (12*k)) : ℕ := 65537+19*(finProdFinEquiv (v.2,rot _ v.1)).val

theorem demoNames_injective (k : ℕ) : Function.Injective (demoNames k) := by
  intro x y eq
  unfold demoNames at eq
  have nums : (finProdFinEquiv (x.2,rot _ x.1)).val=(finProdFinEquiv (y.2,rot _ y.1)).val:=by omega
  have pair:=finProdFinEquiv.injective (Fin.ext nums)
  exact Prod.ext ((rot _).injective (congrArg Prod.snd pair)) (congrArg Prod.fst pair)

end PhysicalPnp.WiringCrossedNames
