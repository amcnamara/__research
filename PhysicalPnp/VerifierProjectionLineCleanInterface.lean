import PhysicalPnp.VerifierProjectionLineClean
import PhysicalPnp.ProjectedWitnessInverse
import PhysicalPnp.ReversibleLineQuantum

/-! The cleaned apparatus has a public length-generated opcode stream.
It acts by a basis permutation also in the tensor-product model.
Polynomial-time selection refers to preimages of exposed readings
when the public file is available and the private mask is absent. -/
namespace PhysicalPnp.VerifierProjectionLine.Clean

open ReversibleLine
open BinarySATMembership (verifier)
open private carry backward copyGate from PhysicalPnp.VerifierProjectionLineClean

attribute [local irreducible] BinarySATMembership.verifier

inductive Operation where
  | forward (op : Opcode) | inverse (op : Opcode) | copy
  deriving DecidableEq, Fintype, Repr

def script (n : ℕ) : List (ℕ×Operation) :=
  let cs:=instructions n
  cs.map (fun r=>(r.pos,.forward r.op)) ++ [(0,.copy)] ++ cs.reverse.map (fun r=>(r.pos,.inverse r.op))

noncomputable def decode : ℕ×Operation→Gate (Alphabet×Bool)
  | (j,.forward op)=>carry ⟨j,library op⟩
  | (j,.inverse op)=>carry (backward ⟨j,library op⟩)
  | (j,.copy)=>⟨j,(copyGate (port verifier)).table⟩

theorem script_eq (n : ℕ) : (script n).map decode=gates n := by
  simp only [script, List.map_append, List.map_map, List.map_reverse,gates,schedule,VerifierProjectionLine.gates]
  rfl

theorem script_length (n : ℕ) : (script n).length=2*(instructions n).length+1 := by
  simpa only [←script_eq,List.length_map] using (resources n).2

theorem script_bound (n : ℕ) : (script n).length ≤ 2*(2453*(6*49^2+2)*(n+1)^16)+1 := by
  rw [script_length]
  have h := gates_bound n
  omega

theorem opcode_count : Fintype.card Operation=9 := by decide

noncomputable local instance : DecidableEq (Alphabet×Bool) := Classical.decEq _

/-- Equality of full basis states includes all public and private data,
the record, and every other work register. -/
theorem basis (x w : Word) (b : Bool) :
    let layers:=Quantum.layers (slots x.length) (gates x.length) (resources x.length).1
    (QuantumCausalCircuit.totalUnit layers : QuantumSiteAlgebra.Op _ (Alphabet×Bool))
      (QuantumSearchRegister.mode (prepared x w b))=
        QuantumSearchRegister.mode (prepared x w (b ^^ read x w)) :=
  (Quantum.layers_basis _ (resources x.length).1 _).trans (congrArg QuantumSearchRegister.mode (clean x w b))

noncomputable def reading (x w : Word) : Word×Bool := observation (evolution x.length (prepared x w false))

theorem reading_eq (x w : Word) : reading x w=(x,read x w) := by
  simpa only [Bool.false_xor] using observed x w false

def Selects (b : Bool) (f : Word→Word) : Prop :=
  ∀x : Word,(∃w : Word,w.length=x.length ∧ reading x w=(x,b)) →
    (f x).length=x.length ∧ reading x (f x)=(x,b)

theorem selects_iff (b : Bool) (f : Word→Word) : Selects b f ↔ ProjectedWitnessInverse.Selects b f := by
  simp [Selects,ProjectedWitnessInverse.Selects,reading_eq]

theorem both_iff :
    (∃f : Bool→Word→Word,∀b,MachineReduction.Writes (f b) ∧ Selects b (f b)) ↔ PEqualsNP := by
  simpa only [selects_iff] using ProjectedWitnessInverse.both_iff

end PhysicalPnp.VerifierProjectionLine.Clean
