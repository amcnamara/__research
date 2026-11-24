import PhysicalPnp.QuantumCausalCircuit
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The pulled observable is conjugation by the full circuit. For
norm-preserving gates its expectation in the initial ket is the physical
final expectation. A remote norm-preserving perturbation cannot affect
any local reading before its causal cone reaches the detector. -/

namespace PhysicalPnp.QuantumCausalCircuit

variable {I R : Type*} [DecidableEq I] [Semiring R] [Algebra ℂ R]

def layerUnit {N : Net I R} : List (Gate N)→Rˣ
  | []=>1
  | g::gs=>layerUnit gs*g.u

theorem layer_eval {N : Net I R} (gs : List (Gate N)) (a : R) :
    layer gs a=(↑((layerUnit gs)⁻¹):R)*a*↑(layerUnit gs) := by
  induction gs with
  | nil => simp [layer,layerUnit]
  | cons g gs ih =>
    change g.pull (layer gs a)=_
    rw [ih]
    simp only [Gate.pull,layerUnit,mul_inv_rev,Units.val_mul,mul_assoc]

def totalUnit {L : ℕ} {N : Net (Fin L) R} : List (Layer N)→Rˣ
  | []=>1
  | l::ls=>layerUnit l.gates*totalUnit ls

theorem pull_eval {L : ℕ} {N : Net (Fin L) R} (ls : List (Layer N)) (a : R) :
    pull ls a=(↑((totalUnit ls)⁻¹):R)*a*↑(totalUnit ls) := by
  induction ls generalizing a with
  | nil => simp [pull,totalUnit]
  | cons l ls ih =>
    change pull ls (layer l.gates a)=_
    rw [ih,layer_eval]
    simp only [totalUnit,mul_inv_rev,Units.val_mul,mul_assoc]

section Hilbert
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev End (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := Module.End ℂ H

def Preserves (u : End H) := ∀v,‖u v‖=‖v‖

private def isometry (u : End H) (h : Preserves u) : H→ₗᵢ[ℂ]H := ⟨u,h⟩

private theorem mul_preserves {u v : End H} (hu : Preserves u) (hv : Preserves v) : Preserves (u*v) :=
  fun x=>(hu (v x)).trans (hv x)

private theorem layer_preserves {N : Net I (End H)} (gs : List (Gate N))
    (unitary : ∀g∈gs,Preserves (g.u:End H)) : Preserves (layerUnit gs:End H) := by
  induction gs with
  | nil => exact fun _=>rfl
  | cons g gs ih =>
    exact mul_preserves (ih fun j hj=>unitary j (List.mem_cons_of_mem _ hj)) (unitary g List.mem_cons_self)

theorem circuit_preserves {L : ℕ} {N : Net (Fin L) (End H)} (ls : List (Layer N))
    (unitary : ∀l∈ls,∀g∈l.gates,Preserves (g.u:End H)) : Preserves (totalUnit ls:End H) := by
  induction ls with
  | nil => exact fun _=>rfl
  | cons l ls ih =>
    exact mul_preserves (layer_preserves _ (unitary l List.mem_cons_self))
      (ih fun k hk=>unitary k (List.mem_cons_of_mem _ hk))

def expectation (a : End H) (v : H) := ⟪v,a v⟫_ℂ

theorem heisenberg {L : ℕ} {N : Net (Fin L) (End H)} (ls : List (Layer N))
    (unitary : ∀l∈ls,∀g∈l.gates,Preserves (g.u:End H)) (a : End H) (v : H) :
    expectation a ((totalUnit ls:End H) v)=expectation (pull ls a) v := by
  let u := totalUnit ls
  have inner := (isometry (u:End H) (circuit_preserves ls unitary)).inner_map_map v ((pull ls a) v)
  change ⟪(u:End H) v,(u:End H) ((pull ls a) v)⟫_ℂ=_ at inner
  have cancel : (u:End H)*pull ls a=a*(u:End H) := by
    rw [pull_eval]
    change (u:End H)*((↑(u⁻¹):End H)*a*(u:End H))=_
    simp only [←mul_assoc,Units.mul_inv,one_mul]
  exact (congrArg (fun z=>⟪(u:End H) v,z⟫_ℂ) (DFunLike.congr_fun cancel v)).symm.trans inner

/-- The initial state may be entangled across the circuit. The remote
operator acts on that state before local evolution. -/
theorem no_signal {L : ℕ} {N : Net (Fin L) (End H)} (ls : List (Layer N))
    (unitary : ∀l∈ls,∀g∈l.gates,Preserves (g.u:End H))
    (a : End H) (origin : a∈N.algebra (initialRegion L 0)) (j : Fin L) (far : ls.length<j.val)
    (b : End H) (localBit : b∈N.algebra {j}) (physical : Preserves b) (v : H) :
    expectation a ((totalUnit ls:End H) (b v))=expectation a ((totalUnit ls:End H) v) := by
  rw [heisenberg ls unitary,heisenberg ls unitary]
  have comm := DFunLike.congr_fun (far_commutes ls a origin j far b localBit).eq v
  change pull ls a (b v)=b (pull ls a v) at comm
  change ⟪b v,pull ls a (b v)⟫_ℂ=⟪v,pull ls a v⟫_ℂ
  rw [comm]
  exact (isometry b physical).inner_map_map _ _

end Hilbert
end PhysicalPnp.QuantumCausalCircuit
