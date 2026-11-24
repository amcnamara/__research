import PhysicalPnp.TourSwitchClauseStationaryCounts
import PhysicalPnp.PermutationCycleGapMode
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Linear stationary records form the zero-energy subspace over the complex
numbers. Its dimension on each setting counts failed rows. Averaging the
dimension for independent public switch biases uses only one-clause means. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Equiv Equiv.Perm Std.Sat

def stationarySpace (p : Perm V) (K : Type*) [Field K] : Submodule K (V→K) where
  carrier := {f | ∀v,f (p v)=f v}
  zero_mem' := fun _=>rfl
  add_mem' := fun {_ _} hf hg v=>congrArg₂ (·+·) (hf v) (hg v)
  smul_mem' := fun c _ hf v=>congrArg (c*·) (hf v)

theorem mem_stationarySpace (p : Perm V) (K : Type*) [Field K] (f : V→K) :
    f∈stationarySpace p K ↔ ∀v,f (p v)=f v := Iff.rfl

theorem energy_kernel [Fintype V] (p : Perm V) (f : V→ℂ) :
    PermutationCycleGap.energy p f=0 ↔ f∈stationarySpace p ℂ :=
  PermutationCycleGap.energy_zero_iff p f

def linearRecords (r : Block b→Phase s) (generates : ∀j,r j≠0→IsUnit (r j)) (K : Type*) [Field K] :
    stationarySpace (router r) K ≃ₗ[K] (Option (Dead r)→K) where
  toFun f k := f.1 (representative r k)
  invFun g := ⟨fun v=>g (sector r v),fun v=>congrArg g (sector_step r v)⟩
  left_inv f := Subtype.ext (funext (fun v=>(stationary_value r generates f.1 f.2 v).symm))
  right_inv g := funext (fun k=>congrArg g (sector_representative r k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem stationary_rank (r : Block b→Phase s) (generates : ∀j,r j≠0→IsUnit (r j)) (K : Type*) [Field K] :
    Module.finrank K (stationarySpace (router r) K)=1+s*Fintype.card {j // r j=0} := by
  rw [(linearRecords r generates K).finrank_eq,Module.finrank_fintype_fun_eq_card]
  simp [Dead,add_comm]

theorem program_rank (F : CNF (Fin n)) (a : Fin n→Bool) (K : Type*) [Field K] :
    Module.finrank K (stationarySpace (program (slots F) F a) K)=1+slots F*EqualityChainCut.violations F a := by
  rw [program_eq,stationary_rank _ (prime_generates _ (slot_prime F)),
    failed_blocks F a _ (slot_large F) (slot_prime F).two_le]

/-- Independent switch settings with rational biases `p` give this exact
mean. The right side is the materialized sum of per-clause probabilities in
`ClauseProductMean.mean`; setting every bias to one half gives the uniform law. -/
theorem rank_mean (F : CNF (Fin n)) (p : Fin n→ℚ) (K : Type*) [Field K] :
    (∑a,ClauseProductMean.mass p a*(Module.finrank K (stationarySpace (program (slots F) F a) K):ℚ))=
      1+(slots F:ℚ)*ClauseProductMean.mean F p := by
  simp_rw [program_rank,Nat.cast_add,Nat.cast_one,Nat.cast_mul,mul_add,mul_one]
  rw [Finset.sum_add_distrib,ClauseProductMean.mass_sum,ClauseProductMean.mean_eq,Finset.mul_sum]
  apply congrArg (1+·)
  apply Finset.sum_congr rfl
  intro x _
  ring

end PhysicalPnp.TourSwitchClauseRouter
