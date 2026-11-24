import PhysicalPnp.QuantumCausalRouting
import PhysicalPnp.QuantumCausalFiles
import PhysicalPnp.QuantumSiteAlgebraPermute

/-! A circuit of reversible two-site quantum gates attains the causal
deadline. Adjacent swaps move the distant sign home. A single controlled
NOT combines it with the other relevant sign as it passes that site. -/

namespace PhysicalPnp.QuantumCausalFiles

open QuantumCausalCircuit
open QuantumSiteAlgebra (Op file filePort fileLength pairUnit projector)
open QuantumSearchRegister (mode mode_norm)
open QuantumCoolingPinned (Bits)
open scoped InnerProductSpace
noncomputable section

private def edgeGate (a i j : Fin L) (ne : i≠j) : Gate (cells L Bool) where
  sites := {i,j}
  u := pairUnit ne (QuantumCausalRouting.gate (decide (i=a)))
  forward := QuantumSiteAlgebra.pairUnit_mem _ (by simp) (by simp) _ _
  backward := QuantumSiteAlgebra.pairUnit_inv_mem _ (by simp) (by simp) _ _

private theorem next_diff {r L : ℕ} (h : r+1<L) : (⟨r,by omega⟩ : Fin L)≠⟨r+1,h⟩ := by
  intro eq; have := congrArg Fin.val eq; simp at this

private def edgeLayer (a : Fin L) (r : ℕ) (h : r+1<L) : Layer (cells L Bool) where
  gates := [edgeGate a ⟨r,by omega⟩ ⟨r+1,h⟩ (next_diff h)]
  independent := by simp [parallel]
  neighbors := by
    intro g mem i hi j hj
    simp only [List.mem_singleton] at mem
    subst g
    simp only [edgeGate,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp
    omega

/-- Reverse-time ordering agrees with the Heisenberg representation of
a circuit. The highest-numbered edge acts first on the input ket. -/
def sweep (a : Fin L) : (r : ℕ) → (r<L) → Circuit L
  | 0,_=>[]
  | r+1,h=>sweep a r (by omega)++[edgeLayer a r h]

theorem sweep_depth (a : Fin L) (r : ℕ) (h : r<L) : (sweep a r h).length=r := by
  induction r with
  | zero=>rfl
  | succ r ih=>simp [sweep,ih]

theorem sweep_unitary (a : Fin L) (r : ℕ) (h : r<L) :
    ∀l∈sweep a r h,∀g∈l.gates,Preserves (H:=QuantumSiteAlgebra.H (Fin L) Bool) (g.u:Op (Fin L) Bool) := by
  induction r with
  | zero=>simp [sweep]
  | succ r ih=>
    intro l hit g inside
    rcases List.mem_append.mp hit with before|last
    · exact ih (by omega) l before g inside
    · obtain rfl := List.mem_singleton.mp last
      obtain rfl := List.mem_singleton.mp inside
      exact QuantumSiteAlgebra.pairUnit_norm _ _

private theorem total_append {R : Type*} [Semiring R] [Algebra ℂ R] {N : Net (Fin L) R}
    (ls cs : List (Layer N)) : totalUnit (ls++cs)=totalUnit ls*totalUnit cs := by
  induction ls with
  | nil=>simp [totalUnit]
  | cons l ls ih=>simp [totalUnit,ih,mul_assoc]

theorem routed (a : Fin L) (r : ℕ) (h : r<L) (x : Fin L→Bool) :
    (totalUnit (sweep a r h):Op _ Bool) (mode x)=mode (QuantumCausalRouting.move a r h x) := by
  induction r generalizing x with
  | zero=>rfl
  | succ r ih=>
    rw [sweep,total_append,Units.val_mul,Module.End.mul_apply]
    have gateStep : (totalUnit [edgeLayer a r h]:Op _ Bool) (mode x) =
        mode (QuantumCausalRouting.edge a ⟨r,by omega⟩ ⟨r+1,h⟩ x) := by
      simpa [totalUnit,layerUnit,edgeLayer,edgeGate,QuantumCausalRouting.edge,QuantumSiteAlgebra.pairWord,
        QuantumSiteAlgebra.writePair] using
        QuantumSiteAlgebra.pairUnit_mode (next_diff h)
          (QuantumCausalRouting.gate (decide ((⟨r,by omega⟩:Fin L)=a))) x
    rw [gateStep,ih]
    rfl

private def lastIndex (tail : Bits n) : Fin (fileLength tail) := filePort tail true
private def origin (tail : Bits n) : Fin (fileLength tail) := ⟨0,by have := QuantumSiteAlgebra.file_large tail; omega⟩

def localCircuit (tail : Bits n) := sweep (filePort tail false) (lastIndex tail).val (lastIndex tail).isLt

theorem local_depth (tail : Bits n) : (localCircuit tail).length=fileLength tail-4 :=
  sweep_depth ..

theorem local_units (tail : Bits n) : ∀l∈localCircuit tail,∀g∈l.gates,Preserves (H:=QuantumSiteAlgebra.H (Fin (fileLength tail)) Bool) (g.u:Op (Fin (fileLength tail)) Bool) :=
  sweep_unitary (filePort tail false) (lastIndex tail).val (lastIndex tail).isLt

theorem measured (tail : Bits n) (a b : Bool) :
    reading (localCircuit tail) (projector (origin tail) false) (file tail a b) =
      if HistoryCNF.binarySATLanguage (List.ofFn (file tail a b)) then 1 else 0 := by
  let r := lastIndex tail
  let p := filePort tail false
  let x := file tail a b
  let y := QuantumCausalRouting.move p r.val r.isLt x
  have below : p.val<r.val := by
    change 2<fileLength tail-4; have := QuantumSiteAlgebra.file_large tail; omega
  have delivered : y (origin tail)= (a ^^ b) := by
    have arrival := QuantumCausalRouting.arrives p r.val r.isLt x
    rw [if_pos below] at arrival
    exact arrival.trans (congrArg₂ (· ^^ ·) (QuantumSiteAlgebra.file_at_port tail a b false)
      (QuantumSiteAlgebra.file_at_port tail a b true))
  change (expectation (projector _ false) ((totalUnit (sweep p r.val r.isLt):Op _ Bool) (mode x))).re=_
  rw [routed]
  change (⟪mode y,projector (origin tail) false (mode y)⟫_ℂ).re=_
  rw [QuantumSiteAlgebra.projector_mode,delivered,QuantumSiteAlgebra.file_verdict]
  cases a <;> cases b <;> simp [inner_self_eq_norm_sq_to_K,mode_norm]

theorem detector_local (tail : Bits n) :
    projector (origin tail) false∈(cells _ Bool).algebra (initialRegion _ 0) :=
  QuantumSiteAlgebra.projector_mem _ (by simp [origin,initialRegion]) _

end
end PhysicalPnp.QuantumCausalFiles
