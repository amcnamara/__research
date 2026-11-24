import PhysicalPnp.QuantumCausalExpectation
import PhysicalPnp.QuantumSiteAlgebraFiles

/-! Bounded-error local quantum circuits deciding the explicit signed SAT
files must reach the remote literal in their depth. The observable at
cell zero and all circuit gates are common to both files. -/

namespace PhysicalPnp.QuantumCausalFiles

open QuantumCausalCircuit
open QuantumSiteAlgebra (Op bitFlip file filePort fileLength)
open QuantumSearchRegister (mode)
open QuantumCoolingPinned (Bits)

noncomputable section

def cells (L : ℕ) (Q : Type*) [Fintype Q] : Net (Fin L) (Op (Fin L) Q) where
  algebra := QuantumSiteAlgebra.algebra Q
  mono := QuantumSiteAlgebra.mono Q
  disjoint := QuantumSiteAlgebra.disjoint Q

abbrev Circuit (L : ℕ) := List (Layer (cells L Bool))

def reading {L : ℕ} (c : Circuit L) (o : Op (Fin L) Bool) (x : Fin L→Bool) :=
  (expectation o ((totalUnit c:Op (Fin L) Bool) (mode x))).re

/-- All information in a physical expectation, including any Born
probability at the origin, agrees before the last sign arrives. -/
theorem invisible (tail : Bits n) (a b : Bool) (c : Circuit (fileLength tail))
    (unitary : ∀l∈c,∀g∈l.gates,Preserves (H:=QuantumSiteAlgebra.H (Fin (fileLength tail)) Bool) (g.u:Op (Fin (fileLength tail)) Bool))
    (o : Op (Fin (fileLength tail)) Bool) (origin : o∈(cells _ Bool).algebra (initialRegion _ 0))
    (early : c.length<fileLength tail-4) : reading c o (file tail a (!b))=reading c o (file tail a b) := by
  let j := filePort tail true
  have eq := no_signal c unitary o origin j (show c.length<j.val from early)
    (bitFlip j) (QuantumSiteAlgebra.bitFlip_mem {j} (Finset.mem_singleton_self j))
    (QuantumSiteAlgebra.bitFlip_norm j) (mode (file tail a b))
  rw [show j=filePort tail true from rfl,QuantumSiteAlgebra.flip_file_last] at eq
  exact congrArg Complex.re eq

theorem necessary (tail : Bits n) (a : Bool) (c : Circuit (fileLength tail))
    (unitary : ∀l∈c,∀g∈l.gates,Preserves (H:=QuantumSiteAlgebra.H (Fin (fileLength tail)) Bool) (g.u:Op (Fin (fileLength tail)) Bool))
    (o : Op (Fin (fileLength tail)) Bool) (origin : o∈(cells _ Bool).algebra (initialRegion _ 0))
    (correct : ∀b,let r:=reading c o (file tail a b)
      if HistoryCNF.binarySATLanguage (List.ofFn (file tail a b)) then 2/3≤r else r≤1/3) :
    fileLength tail-4≤c.length := by
  by_contra! early
  have yes := correct a
  have no := correct (!a)
  simp only [QuantumSiteAlgebra.file_verdict,beq_self_eq_true,if_true] at yes
  have mismatch : (a==(!a))=false := by cases a <;> rfl
  simp only [QuantumSiteAlgebra.file_verdict,mismatch,Bool.false_eq_true,if_false] at no
  rw [invisible tail a a c unitary o origin early] at no
  linarith

end
end PhysicalPnp.QuantumCausalFiles
