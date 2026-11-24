import PhysicalPnp.HistoryWriterWindow

/-! An exact native Cook–Levin writer for fixed certificate and history
dimensions. The machine handles raw inputs of arbitrary length. Its finite
control may grow with the two fixed dimensions. -/

namespace PhysicalPnp.HistoryWriter

open HistoryCNF
open private top source Source Source.fixed pin from PhysicalPnp.HistoryCNF
open private source_input from PhysicalPnp.HistoryWriterTemplate

/-- The latest observable raw input address in the initial tableau row is d. -/
theorem bounded_prefix (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    encode D e (x.take (d+1)) w d = encode D e x w d := by
  by_cases short : x.length≤d+1
  · rw [List.take_of_length_le short]
  have long : d+1≤x.length := by omega
  have top_eq : top D e (x.take (d+1)) w d = top D e x w d := by
    unfold top
    congr 1; funext j
    let p : ℤ := (j.val:ℤ)-d
    have hj := j.isLt
    have same : source (x.take (d+1)) w p = source x w p := by
      by_cases neg : p<0
      · simp [source,neg]
      have h : p.toNat<d+1 := by dsimp [p] at *; omega
      have h' : p.toNat<(x.take (d+1)).length := by
        rwa [List.length_take,min_eq_left long]
      rw [source_input _ _ _ ⟨by omega,h'⟩,source_input _ _ _ ⟨by omega,by omega⟩]
      simp
    exact congrArg (pin e (D.load (decide (p=0))) j) same
  simp [encode,named,top_eq]

/-- The original canonical word from BinarySATReduction, including all
variable indices, is written with a constant clock for fixed w and d. -/
theorem writes_constant (V : Machine) (e : V.device.State ≃ Fin k) (w d : ℕ) :
    MachineReduction.Writes (BinarySATReduction.historyWord V e (Polynomial.C w) (Polynomial.C d)) := by
  let f := fun a : Window.Image (d+1) => serialize (encode V.device e (Window.decode (d+1) a) w d)
  let C := 1 + (2*(variableCount k w d).size+3)*recordBound k w d
  have h := Window.writes (d+1) C f (fun x =>
    (serialize_length _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (encode_records V.device e (Window.decode (d+1) (Window.observe x)) w d)) 1))
  have eq : (fun x=>f (Window.observe x)) =
      BinarySATReduction.historyWord V e (Polynomial.C w) (Polynomial.C d) := by
    funext x
    change serialize (encode V.device e (Window.decode (d+1) (Window.observe x)) w d)=_
    rw [Window.sees,bounded_prefix]
    exact congrArg₂ (fun u v=>serialize (encode V.device e x u v))
      (Polynomial.eval_C (x:=x.length)).symm (Polynomial.eval_C (x:=x.length)).symm
  exact eq ▸ h

end PhysicalPnp.HistoryWriter
