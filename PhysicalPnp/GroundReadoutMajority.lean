import PhysicalPnp.SignedGroundMedian

/-! Binary observations of a single attractive ground state preserve Boolean
majority, even when coordinates overlap and hidden spins are arbitrary.
A fixed cover pattern extends the statement to signed networks. -/

namespace PhysicalPnp.GroundReadoutMajority

open SignedGroundMedian (middle combine Covers energy)
open SignedCut (Network)

structure Probe (V : Type*) where
  left : V
  right : V
  permits : Bool → Bool → Bool

def Probe.test (p : Probe V) (s : V → Bool) := p.permits (s p.left) (s p.right)

private theorem pair_middle : ∀ (a b c d e f : Bool),
    let p := (middle a b c,middle d e f)
    p=(a,d) ∨ p=(b,e) ∨ p=(c,f) := by decide

theorem Probe.preserved (p : Probe V) (x y z : V → Bool)
    (hx : p.test x=true) (hy : p.test y=true) (hz : p.test z=true) :
    p.test (combine middle x y z)=true := by
  let applyPair := fun t : Bool × Bool => p.permits t.1 t.2
  obtain h|h|h := pair_middle (x p.left) (y p.left) (z p.left) (x p.right) (y p.right) (z p.right)
  · exact (congrArg applyPair h).trans hx
  · exact (congrArg applyPair h).trans hy
  · exact (congrArg applyPair h).trans hz

def Ground [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (f : V → Bool → ℝ)
    (A : ℝ) (checks : I → Probe V) (s : V → Bool) :=
  energy G w f s=A ∧ ∀ i, (checks i).test s=true

theorem merge_ground [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (f : V → Bool → ℝ)
    (pos : ∀ e, 0 ≤ w e) (A : ℝ) (floor : ∀ s, A ≤ energy G w f s)
    (pin : Fin k → V) (cover : Covers G pin) (checks : I → Probe V) (x y z : V → Bool)
    (agree : ∀ i, x (pin i)=y (pin i) ∧ y (pin i)=z (pin i))
    (gx : Ground G w f A checks x) (gy : Ground G w f A checks y) (gz : Ground G w f A checks z) :
    Ground G w f A checks (combine middle x y z) := by
  have h := SignedGroundMedian.middle_energy G w f pos pin cover x y z agree A floor
  rw [gx.1,gy.1,gz.1] at h
  exact ⟨le_antisymm (by linarith only [h]) (floor _),fun i =>
    (checks i).preserved x y z (gx.2 i) (gy.2 i) (gz.2 i)⟩

/-- A literal port records a physical spin in its own public frame. -/
def read (port : O → V) (frame : O → Bool) (s : V → Bool) (i : O) := frame i ^^ s (port i)

theorem read_middle (port : O → V) (frame : O → Bool) (x y z : V → Bool) :
    read port frame (combine middle x y z) = combine middle (read port frame x) (read port frame y) (read port frame z) :=
  funext fun i => (SignedGroundMedian.middle_flip (frame i) _ _ _).symm

/-- Project arbitrary hidden spins away, keeping all literal ports. Any
system of additional binary tests may be imposed on that same state. -/
theorem projected [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (f : V → Bool → ℝ)
    (pos : ∀ e, 0 ≤ w e) (A : ℝ) (floor : ∀ s, A ≤ energy G w f s) (positive : ∀ e, G.negative e=false)
    (checks : I → Probe V) (port : O → V) (frame : O → Bool) (R : (O→Bool) → Prop)
    (exactly : ∀ u, R u ↔ ∃ s, Ground G w f A checks s ∧ read port frame s=u)
    {a b c : O → Bool} (ha : R a) (hb : R b) (hc : R c) : R (combine middle a b c) := by
  obtain ⟨x,gx,rfl⟩ := (exactly _).mp ha
  obtain ⟨y,gy,rfl⟩ := (exactly _).mp hb
  obtain ⟨z,gz,rfl⟩ := (exactly _).mp hc
  have covered : Covers G (Fin.elim0 : Fin 0 → V) := fun e h => by simp [positive e] at h
  exact (exactly _).mpr ⟨_,merge_ground G w f pos A floor _ covered checks x y z
    (fun i => i.elim0) gx gy gz,read_middle ..⟩

end PhysicalPnp.GroundReadoutMajority
