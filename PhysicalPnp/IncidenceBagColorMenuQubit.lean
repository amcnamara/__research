import PhysicalPnp.IncidenceBagColorMenuInstrument
import PhysicalPnp.IncidenceBagColorSATMenuNative
import PhysicalPnp.QuantumSearchDecisionBitsBorn

/-! One actual forced sign in a qubit. A computational-basis measurement
recovers it perfectly; a complementary readout has equal Born weights for
both outcomes on each of the two original SAT files. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum
open Matrix
open scoped Matrix ComplexOrder
open QuantumSearchMixedAdvice (Density)
open private hadamardMatrix scale scale_star scale_mul from PhysicalPnp.QuantumSearchDecisionBitsBorn
noncomputable section

def signQubit (x : Word) := label (SAT.Native.Witness.valuation x (Menu.Native.mask x) 0)

def complementary (o : Bool) : Positive Bool :=
  let H : Op Bool:=QuantumSearchDecisionBits.hadamard
  ⟨Hᴴ*(projector o).val*H,(projector o).property.conjTranspose_mul_mul_same H⟩

theorem complementary_complete : (∑o : Bool,(complementary o).val)=1 := by
  let H : Op Bool:=QuantumSearchDecisionBits.hadamard
  have full : (∑o : Bool,(projector o).val)=(1:Op Bool) := by
    ext i j
    cases i <;> cases j <;> simp [Fintype.sum_bool,projector,Matrix.one_apply]
  change (∑o : Bool,Hᴴ*(projector o).val*H)=1
  rw [←Finset.sum_mul,←Finset.mul_sum,full,Matrix.mul_one]
  exact QuantumSearchDecisionBits.hadamard.property.1

theorem unbiased (i o : Bool) : born (label i) (complementary o)=1/2 := by
  cases i <;> cases o <;>
    norm_num [born,label,projector,complementary,QuantumSearchDecisionBits.hadamard,
      hadamardMatrix,Matrix.trace,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.conjTranspose_apply,
      Fintype.sum_bool,scale_star,scale_mul]

theorem file_readouts (s : Bits 1) (o : Bool) :
    born (signQubit (file s)) (projector o)=(if s 0=o then 1 else 0) ∧
    born (signQubit (file s)) (complementary o)=1/2 := by
  have sign:=Menu.Native.decoded s 0
  change SAT.Native.Witness.valuation (file s) (Menu.Native.mask (file s)) 0=s 0 at sign
  rw [signQubit,sign]
  exact ⟨observed ..,unbiased ..⟩

end
end PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum
