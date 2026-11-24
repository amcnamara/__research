import PhysicalPnp.HistoryWriterTemplate
import PhysicalPnp.BinarySATRaw

/-! The output wiring of the bounded tableau can be generated before seeing
the input bits. A wire is either a constant or a single original input bit.
Each input bit occurs once, as the sign of its own unit clause. -/

namespace PhysicalPnp.HistoryWriter.Wires

open Std.Sat HistoryCNF Template
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

abbrev Wire (n : ℕ) := Bool ⊕ Fin n

def value (x : Fin n→Bool) : Wire n → Bool := Sum.elim id x

def pin (i : Fin n) : List (Wire n) :=
  [.inl true,.inl true,.inr i] ++ (BinarySATRaw.digitsCode i.val.bits ++ [false]).map Sum.inl

def plan (D : LocalDevice) (e : D.State ≃ Fin k) (n w d : ℕ) : List (Wire n) :=
  (List.finRange n).flatMap pin ++
    (serialize ((fixed D e n w d).relabel (index ..))).map Sum.inl

private theorem numbered (i : Fin n) : (index n k w d (.inl i)).val=i.val := rfl

private theorem frame_prefix (xs : List (Fin n)) (a : Fin n→Bool) (rest : CNF (Fin (n+variableCount k w d))) :
    (xs.flatMap pin).map (value a) ++ serialize rest =
      serialize (xs.map (fun i => [(index n k w d (.inl i), a i)]) ++ rest) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (pin i ++ xs.flatMap pin).map (value a) ++ serialize rest =
      true :: (frame emitLiteral ([(i.val,a i)] : CNF.Clause ℕ) ++
        serialize (xs.map (fun j=>[(index n k w d (.inl j), a j)]) ++ rest))
    simp [pin,value,BinarySATRaw.digitsCode,frame,emitLiteral,Function.comp_def,← ih]

private theorem list_units (a : Fin n→Bool) :
    (units (k:=k) (w:=w) (d:=d) a).relabel (index ..) =
      (List.finRange n).map (fun i=>[(index n k w d (.inl i),a i)]) := by
  simp [units,LocalCNF.each,List.ofFn_eq_map,CNF.relabel,CNF.Clause.relabel,
    List.map_flatten,List.map_map,Function.comp_def]

  induction List.finRange n with
  | nil => rfl
  | cons i xs ih => simpa using ih

/-- Materializing the complete plan produces the canonical, parsable word. -/
theorem word (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    (plan D e x.length w d).map (value (fun i=>x[i.val])) = serialize (formula D e x w d) := by
  rw [plan,List.map_append,List.map_map]
  change _ ++ List.map id _ = _
  rw [List.map_id,frame_prefix,formula,CNF.relabel_append,list_units]

/-- Reading only the variable wires gives every original input address once, in order. -/
theorem each_input_once (D : LocalDevice) (e : D.State ≃ Fin k) (n w d : ℕ) :
    (plan D e n w d).filterMap (Sum.elim (fun _=>none) some) = List.finRange n := by
  have discard (bs : Word) : bs.filterMap (fun _=>@none (Fin n))=[] := by
    induction bs <;> simp_all
  simp [discard,plan,pin,List.filterMap_flatMap,List.filterMap_map,Function.comp_def]

def bound (n k w d : ℕ) :=
  1+(2*(n+variableCount k w d)+3)*(2*n+recordBound k w d)

theorem plan_bound (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    (plan D e x.length w d).length ≤ bound x.length k w d := by
  have eq := congrArg List.length (word D e x w d)
  simp only [List.length_map] at eq
  rw [eq]
  apply (serialize_length _).trans
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.size_le.mpr Nat.lt_two_pow_self)) 3) (records_bound D e x w d)

theorem language (V : Machine) (e : V.device.State ≃ Fin k) (s t : Polynomial ℕ) (x : Word) :
    HistoryCNF.binarySATLanguage ((plan V.device e x.length (s.eval x.length) (t.eval x.length)).map
      (value (fun i=>x[i.val]))) = HistoryCNF.binarySATLanguage (BinarySATReduction.historyWord V e s t x) := by
  rw [word]
  apply Bool.eq_iff_iff.mpr
  rw [binarySATLanguage_correct,binarySATLanguage_correct,BinarySATReduction.historyWord,
    serialize_sat_iff,serialize_sat_iff,sat_iff]

end PhysicalPnp.HistoryWriter.Wires
