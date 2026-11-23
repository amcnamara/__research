import PhysicalPnp.IsingGaugeDecision
import PhysicalPnp.IsingSyndromeVerifier
import PhysicalPnp.IsingSignedPatch

/-! Executable arithmetic addresses for the field-free verifier and its
extra selector bond. Both ends of every record describe physical spins. -/

namespace PhysicalPnp.IsingSelectorRecords

open LocalReferenceSpin (Formula)
open PlanarVerifierReadout (rows columns cells)
open IsingGaugeGrid (Vertex Edge State)

def n (F : Formula d) := IsingSyndromeVerifier.spinCount (rows F) (columns F)+cells F
def oldCount (F : Formula d) := IsingSyndromeVerifier.termCount (rows F) (columns F)*9+
  ((rows F+1)*columns F+rows F*(columns F+1))
abbrev m (F : Formula d) := oldCount F+1

def vertex (F : Formula d) : Vertex F ≃ Fin (n F) :=
  ((IsingSyndromeVerifier.spinIndex (rows F) (columns F)).sumCongr finProdFinEquiv).trans finSumFinEquiv

def old (F : Formula d) : Edge F ≃ Fin (oldCount F) :=
  ((IsingSyndromeVerifier.edgeIndex F).sumCongr
    ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def index (F : Formula d) : Option (Edge F) ≃ Fin (m F) :=
  ((old F).optionCongr).trans (finSuccEquiv _).symm

def port (F : Formula d) : Option (Edge F) → Bool → Vertex F × Bool
  | some e, side => IsingGaugeGrid.port F e side
  | none, false => (.inl (IsingGrid.readBit F),false)
  | none, true => (.inr (IsingGaugeGrid.referenceSite F),true)

def endpoint (F : Formula d) (i : Fin (m F)) (side : Bool) : Fin (n F) :=
  vertex F (port F ((index F).symm i) side).1

def negative (F : Formula d) (i : Fin (m F)) :=
  (port F ((index F).symm i) false).2 ^^ (port F ((index F).symm i) true).2

private def bond (F : Formula d) : Option (Edge F) → IsingGates.Bond (Vertex F)
  | some e => IsingGaugeGrid.bond F e
  | none => IsingGaugeDecision.selector F

private theorem bond_cost (a b : Bool × Bool) :
    IsingSignedPatch.edgeCost (a.2 ^^ b.2) a.1 b.1=
      HotChain.mismatch (if a.2 then !a.1 else a.1) (if b.2 then !b.1 else b.1) := by
  rcases a with ⟨a,u⟩; rcases b with ⟨b,v⟩
  cases a <;> cases b <;> cases u <;> cases v <;> rfl

private theorem one (F : Formula d) (x : State F) (e : Option (Edge F)) :
    IsingSignedPatch.edgeCost ((port F e false).2 ^^ (port F e true).2)
      (x (port F e false).1) (x (port F e true).1)=(bond F e).cost x := by
  trans HotChain.mismatch
    (if (port F e false).2 then !x (port F e false).1 else x (port F e false).1)
    (if (port F e true).2 then !x (port F e true).1 else x (port F e true).1)
  · exact bond_cost (x (port F e false).1,(port F e false).2) (x (port F e true).1,(port F e true).2)
  · cases e <;> rfl

theorem records_energy (F : Formula d) (a : Fin (n F)→Bool) :
    (∑ j,IsingSignedPatch.edgeCost (negative F j) (a (endpoint F j false)) (a (endpoint F j true)))=
    IsingGaugeDecision.energy F (a ∘ vertex F) := by
  let x := a ∘ vertex F
  have eq (j : Fin (m F)) : IsingSignedPatch.edgeCost (negative F j) (a (endpoint F j false)) (a (endpoint F j true))
      =(bond F ((index F).symm j)).cost x := one F x _
  simp only [eq]
  rw [(index F).symm.sum_comp (fun e => (bond F e).cost x),Fintype.sum_option]
  exact Nat.add_comm _ _

theorem verifier_size (V : Machine) (w t : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    let r := (PlanarVerifierReadout.resourcePolynomial V w t).eval x.length
    n F≤5*r ∧ m F≤11*r+1 := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  have a : Fintype.card (Vertex F)=n F := by simpa using Fintype.card_congr (vertex F)
  have b : Fintype.card (Edge F)=oldCount F := by simpa using Fintype.card_congr (old F)
  have h := IsingGaugeGrid.verifier_resources V w t x
  change Fintype.card (Vertex F)≤_ ∧ Fintype.card (Edge F)≤_ at h
  rw [a,b] at h
  exact ⟨h.1,Nat.succ_le_succ h.2⟩

end PhysicalPnp.IsingSelectorRecords
