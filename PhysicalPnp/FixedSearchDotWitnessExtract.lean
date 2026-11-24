import PhysicalPnp.FixedSearchDotWitnessSize

/-! A fixed receiver recovers both data words directly from the original bits.
The framing scan also handles arbitrary malformed binary streams
with the same total decoding function. -/
namespace PhysicalPnp.FixedSearch.DotWitness

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open private signs from PhysicalPnp.QuantumCoolingPinned

def letters (b : Bool) : Word := [true,true,false, true,false,true, false,true,b, false,false,!b]

private def values (F : CNF (Fin d)) := F.flatMap (List.map Prod.snd)

private theorem values_append (F G : CNF (Fin d)) : values (F ++ G) = values F ++ values G :=
  List.flatMap_append ..

private theorem scan_values (F : CNF (Fin d)) :
    (QuantumCoolingPinned.scan .top (HistoryCNF.serialize F)).1 = values F := by
  rw [HistoryCNF.serialize, signs]
  simp [values, CNF.relabel, CNF.Clause.relabel, List.flatMap_map, List.map_map, Function.comp_def]

private theorem gate_values (i : Fin n) (b : Bool) : values (gate i b) = letters b := by cases b <;> rfl

private theorem gates_values (is : List (Fin n)) (b : Bits n) :
    values (is.flatMap (fun i => gate i (b i))) = (is.map b).flatMap letters := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, values_append, gate_values, ih]
    rfl

def trailer (n : ℕ) : Word := true :: (List.finRange (width n)).flatMap (fun _ => [true,false])

theorem sign_stream (a b : Bits n) : (QuantumCoolingPinned.scan .top (file a b)).1 =
    List.ofFn a ++ ((List.ofFn b).flatMap letters ++ trailer n) := by
  rw [file, scan_values]
  have left : values (leftRows a) = List.ofFn a := by
    simp [leftRows, values, List.flatMap_map, Function.comp_def, List.ofFn_eq_map, ← List.map_eq_flatMap]
  have dirs : values (Positive.pad (width n)) = (List.finRange (width n)).flatMap (fun _ => [true,false]) := by
    rw [Positive.pad, List.ofFn_eq_map]
    simp only [values, List.flatMap_map]
    rfl
  simp only [formula, rightRows, values_append, left, gates_values, dirs, ← List.ofFn_eq_map, List.append_assoc]
  rfl

theorem sign_count (a b : Bits n) : (QuantumCoolingPinned.scan .top (file a b)).1.length = 17*n+3 := by
  rw [sign_stream]
  have span (bs : Word) : (bs.flatMap letters).length = 12*bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      change 12 + _ = 12*(bs.length+1)
      omega
  have pad (is : List (Fin (width n))) : (is.flatMap (fun _ => [true,false])).length = 2*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  simp only [List.length_append, span, List.length_ofFn, trailer, List.length_cons, pad, List.length_finRange, width]
  omega

/-- Read the ninth sign in each twelve-sign gate group. The total parser uses
false at a missing index, in particular on truncated or malformed streams. -/
def readRight : ℕ → Word → Word
  | 0, _ => []
  | n+1, s => s[8]?.getD false :: readRight n (s.drop 12)

private theorem read_groups (b : Word) (rest : Word) : readRight b.length (b.flatMap letters ++ rest) = b := by
  induction b with
  | nil => rfl
  | cons v bs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readRight]
    change v :: readRight bs.length (bs.flatMap letters ++ rest) = v :: bs
    rw [ih]

def decodeSigns (s : Word) : Word × Word :=
  let n := (s.length - 3)/17
  (s.take n, readRight n (s.drop n))

def payloads (w : Word) : Word × Word := decodeSigns (QuantumCoolingPinned.scan .top w).1

theorem payloads_file (a b : Bits n) : payloads (file a b) = (List.ofFn a, List.ofFn b) := by
  unfold payloads decodeSigns
  rw [sign_count, show (17*n+3-3)/17=n by omega, sign_stream]
  let rest := (List.ofFn b).flatMap letters ++ trailer n
  have l : ((List.ofFn a) ++ rest).take n = List.ofFn a := by
    simpa only [List.length_ofFn] using List.take_left (l₁:=List.ofFn a) (l₂:=rest)
  have r : ((List.ofFn a) ++ rest).drop n = rest := by
    simpa only [List.length_ofFn] using List.drop_left (l₁:=List.ofFn a) (l₂:=rest)
  change (((List.ofFn a) ++ rest).take n, readRight n (((List.ofFn a) ++ rest).drop n)) = _
  rw [l, r]
  exact congrArg (Prod.mk (List.ofFn a)) (by simpa only [List.length_ofFn] using read_groups (List.ofFn b) (trailer n))

theorem file_injective (n : ℕ) : Function.Injective (fun p : Bits n × Bits n => file p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ h
  have eq := congrArg payloads h
  simp only [payloads_file, Prod.mk.injEq] at eq
  exact Prod.ext (List.ofFn_injective eq.1) (List.ofFn_injective eq.2)

end PhysicalPnp.FixedSearch.DotWitness
