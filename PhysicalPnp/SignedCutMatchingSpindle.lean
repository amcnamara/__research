import PhysicalPnp.SignedCutTerminals
import PhysicalPnp.SignedCutSpindleIsing
import PhysicalPnp.SignedCutCoverBudget

/-!
Separate all four negative bonds of the five-site odd spindle using private
terminals. The resulting 13-site signed network has degree at most four.
Its all-equal state attains the true minimum of four broken bonds, which
have eight distinct endpoints. Fractional routing needs congestion 4/3.
-/

namespace PhysicalPnp.SignedCutMatchingSpindle

open SignedCutTerminals (Site Supply split bonds port)
open SignedCutMultiflow (Flow)

abbrev Demand := SignedCutSpindle.Demand 3
abbrev Vertex := Site (SignedCutSpindle.Vertex 3) Demand
abbrev Positive := Supply (SignedCutSpindle.Spoke 3) Demand
abbrev Bond := Positive ⊕ Demand

def network := split (SignedCutSpindle.network 3)
def ising := bonds network
def flat : Vertex → Bool := fun _ => false

theorem counts : Fintype.card Vertex = 13 ∧ Fintype.card Positive = 14 ∧
    Fintype.card Demand = 4 ∧ Fintype.card Bond = 18 := by decide

theorem broken_count : (Finset.univ.filter (fun e : Bond => SignedCut.cost ising flat e ≠ 0)).card = 4 := by
  decide

theorem matching : Function.Injective (fun p : {e : Bond // SignedCut.cost ising flat e ≠ 0} × Bool =>
    port ising p.1.val p.2) :=
  SignedCutTerminals.matching _

/-- Old sites have four incident bonds; private sites have two. -/
theorem incident_count (v : Vertex) :
    (SignedCutCoverBudget.incident ising v).card = Sum.elim (fun _ => 4) (fun _ => 2) v := by
  revert v
  decide

theorem degree (v : Vertex) : (SignedCutCoverBudget.incident ising v).card ≤ 4 := by
  rw [incident_count]
  cases v <;> simp

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 4096 in
/-- The unit signed graph has neither loops nor repeated undirected bonds. -/
theorem simple : (∀ e, ising.left e ≠ ising.right e) ∧
    (∀ e f, (ising.left e = ising.left f ∧ ising.right e = ising.right f) ∨
      (ising.left e = ising.right f ∧ ising.right e = ising.left f) → e = f) := by
  constructor
  · decide
  · have unique : ∀ p : Bond × Bond,
        (ising.left p.1 = ising.left p.2 ∧ ising.right p.1 = ising.right p.2) ∨
        (ising.left p.1 = ising.right p.2 ∧ ising.right p.1 = ising.left p.2) → p.1 = p.2 := by
      decide
    exact fun e f => unique (e,f)

theorem ground_energy : (∀ x : Vertex → Bool, 4 ≤ SignedCut.energy ising x) ∧
    SignedCut.energy ising flat = 4 := by
  constructor
  · apply (SignedCutTerminals.ground_bound_iff (SignedCutSpindle.network 3) 4).2
    exact (SignedCutSpindle.odd_ground (n := 3) (by decide)).1
  · exact SignedCutTerminals.flat_energy network

theorem safe_cuts (x : Vertex → Bool) : 0 ≤ SignedCut.weight ising flat x := by
  apply (SignedCut.optimal_iff ising flat).2 _ x
  simpa only [ground_energy.2] using ground_energy.1

/-- The bound quantifies over every real current family with unit divergence
at the private terminals, including fractional splits and circulations. -/
theorem routable_iff (C : ℝ) : (∃ F : Flow network, ∀ e, F.load e ≤ C) ↔ 4/3 ≤ C := by
  change (∃ F : Flow (split (SignedCutSpindle.network 3)), ∀ e, F.load e ≤ C) ↔ _
  rw [SignedCutTerminals.routable_iff, SignedCutSpindle.routable_iff (by decide : 2 ≤ 3)]
  norm_num1
  exact ⟨And.left, fun h => ⟨h, by linarith⟩⟩

theorem no_unit_routing : ¬∃ F : Flow network, ∀ e, F.load e ≤ 1 := by
  rw [routable_iff]
  norm_num

noncomputable def routing : Flow network :=
  SignedCutTerminals.lift (SignedCutSpindle.routing (by decide : 0 < 3))

theorem routing_load (e : Positive) :
    routing.load e = Sum.elim (fun _ => (4/3 : ℝ)) (fun _ => 1) e := by
  rcases e with e | p
  · change (SignedCutSpindle.routing (by decide : 0 < 3)).load e = 4/3
    rw [SignedCutSpindle.spoke_load (by decide : 2 ≤ 3)]
    norm_num
  · exact SignedCutTerminals.terminal_load routing p

end PhysicalPnp.SignedCutMatchingSpindle
