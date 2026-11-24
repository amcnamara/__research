import PhysicalPnp.QuantumSiteAlgebraBits
import PhysicalPnp.QuantumSearchDecisionBits

/-! Four literal-polarity settings of the serialized unit-clause control
occupy a common tensor register. A unitary on one physical site changes
exactly one of the two polarities in its computational basis state. -/
namespace PhysicalPnp.QuantumSiteAlgebra

open QuantumCoolingPinned (Bits)
open QuantumSearchRegister (mode)
open QuantumSearchDecisionBits (ports address length_lower reads)
open QuantumSearchDecisionRaw (raw decision single_bit)
open private input common_length change_first from PhysicalPnp.QuantumSearchDecisionBits
open private ending ending_size from PhysicalPnp.QuantumSearchDecisionRaw

noncomputable section

def fileLength (tail : Bits n) := (raw (input tail false) false).length

theorem file_length (tail : Bits n) (a b : Bool) :
    (raw (Fin.cons (α:=fun _ : Fin (n+1) => Bool) a tail) b).length = fileLength tail :=
  common_length tail a b

theorem file_large (tail : Bits n) : 9 ≤ fileLength tail := length_lower _ _

def filePort (tail : Bits n) : Bool ↪ Fin (fileLength tail) :=
  ports (fileLength tail) (file_large tail)

theorem file_port_first (tail : Bits n) : (filePort tail false).val = 2 := rfl
theorem file_port_last (tail : Bits n) : (filePort tail true).val = fileLength tail - 4 := rfl

def file (tail : Bits n) (a b : Bool) (i : Fin (fileLength tail)) : Bool :=
  (raw (input tail a) b).get (Fin.cast (common_length tail a b).symm i)

theorem file_spelling (tail : Bits n) (a b : Bool) :
    List.ofFn (file tail a b) = raw (Fin.cons (α:=fun _ : Fin (n+1) => Bool) a tail) b := by
  apply List.ext_getElem
  · simpa using (file_length tail a b).symm
  · intro i _ _
    rw [List.getElem_ofFn]
    rfl

theorem file_verdict (tail : Bits n) (a b : Bool) :
    HistoryCNF.binarySATLanguage (List.ofFn (file tail a b)) = (a==b) := by
  rw [file_spelling]
  exact Bool.eq_iff_iff.mpr ((decision ..).trans beq_iff_eq.symm)

private theorem at_index (tail : Bits n) (a b : Bool) (i : Fin (fileLength tail)) :
    some (file tail a b i) = (raw (input tail a) b)[i.val]? := by
  have bound : i.val < (raw (input tail a) b).length := lt_of_lt_of_eq i.isLt (common_length tail a b).symm
  exact (List.getElem?_eq_getElem bound).symm

theorem file_at_port (tail : Bits n) (a b port : Bool) :
    file tail a b (filePort tail port) = if port then b else a := by
  have eq : Fin.cast (common_length tail a b).symm (filePort tail port) =
      ports _ (length_lower (input tail a) b) port := by
    apply Fin.ext
    change address (fileLength tail) port = address (raw (input tail a) b).length port
    rw [common_length]; rfl
  change (raw (input tail a) b).get _ = _
  rw [eq, reads]
  cases port <;> rfl

private theorem change_last (w : Bits (n+1)) (q : ℕ) (off : q ≠ (raw w false).length-4) :
    (raw w false)[q]? = (raw w true)[q]? := by
  obtain ⟨pre,h⟩ := single_bit w
  have len : (raw w false).length-4 = pre.length := by simp [h, ending_size]
  rw [len] at off
  rw [h,h]
  by_cases left : q < pre.length
  · rw [List.getElem?_append_left left, List.getElem?_append_left left]
  · have le : pre.length ≤ q := by omega
    rw [List.getElem?_append_right le, List.getElem?_append_right le]
    cases hd : q-pre.length with
    | zero => omega
    | succ k => rfl

theorem toggle_file_first (tail : Bits n) (a b : Bool) :
    flipWord (filePort tail false) (file tail a b) = file tail (!a) b := by
  funext i
  by_cases atPort : i=filePort tail false
  · subst i; simp [flipWord, file_at_port]
  · rw [flipWord, Function.update_of_ne atPort]
    have diff : i.val ≠ 2 := fun hi => atPort (Fin.ext hi)
    apply Option.some.inj
    rw [at_index, at_index]
    cases a
    · exact change_first tail b _ diff
    · exact (change_first tail b _ diff).symm

theorem toggle_file_last (tail : Bits n) (a b : Bool) :
    flipWord (filePort tail true) (file tail a b) = file tail a (!b) := by
  funext i
  by_cases atPort : i=filePort tail true
  · subst i; simp [flipWord, file_at_port]
  · rw [flipWord, Function.update_of_ne atPort]
    have diff : i.val ≠ (raw (input tail a) false).length-4 := by
      rw [common_length]
      exact fun hi => atPort (Fin.ext hi)
    apply Option.some.inj
    rw [at_index, at_index]
    cases b
    · exact change_last _ _ diff
    · exact (change_last _ _ diff).symm

theorem flip_file_first (tail : Bits n) (a b : Bool) :
    bitFlip (filePort tail false) (mode (file tail a b)) = mode (file tail (!a) b) := by
  rw [flip_mode, toggle_file_first]

theorem flip_file_last (tail : Bits n) (a b : Bool) :
    bitFlip (filePort tail true) (mode (file tail a b)) = mode (file tail a (!b)) := by
  rw [flip_mode, toggle_file_last]

theorem file_measurement (tail : Bits n) (a b port q : Bool) :
    ‖projector (filePort tail port) q (mode (file tail a b))‖^2 =
      if (if port then b else a)=q then (1:ℝ) else 0 := by
  rw [measured_basis, file_at_port]

end
end PhysicalPnp.QuantumSiteAlgebra
