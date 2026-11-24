import PhysicalPnp.QuantumSearchOne
import Mathlib.Data.Fin.Tuple.Basic

/-! One phase query on a known four-candidate cell. A reflection about
the uniform preparation sends the marked state to its address with
certainty. Consequently exactly n retained classical bits suffice for
exactly one coherent equality query on all (n+2)-bit targets. -/

namespace PhysicalPnp.QuantumSearchOne

open QuantumSearchHybrid (State Reader pack success run)
open QuantumSearchAdvice (Bits)
open scoped InnerProductSpace

noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def uniform (C : Finset X) : State X ℂ := pack (fun i=>if i∈C then 1/2 else 0)

private theorem normalized (C : Finset X) (size : C.card=4) : ‖uniform C‖=1 := by
  have sq : ‖uniform C‖^2=1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _=∑i : X,if i∈C then (1/4:ℝ) else 0 := Finset.sum_congr rfl (fun i _=>by
        by_cases h : i∈C <;> norm_num [uniform,pack,h])
      _=1 := by simp [size]
  nlinarith [norm_nonneg (uniform C)]

private theorem overlap (C : Finset X) (size : C.card=4) (i : X) (hi : i∈C) :
    ⟪uniform C,QuantumSearchHybrid.flip i (uniform C)⟫_ℂ=1/2 := by
  have realTwo : starRingEnd ℂ (2:ℂ)=2 := by rw [map_ofNat]
  rw [PiLp.inner_apply]
  calc
    _=∑j : X, ((if j∈C then (1/4:ℂ) else 0) - if j=i then (1/2:ℂ) else 0) :=
      Finset.sum_congr rfl (fun j _=>by
        by_cases same : j=i
        · subst j; norm_num [uniform,pack,QuantumSearchHybrid.flip,hi,RCLike.inner_apply,realTwo]
        · by_cases mem : j∈C <;>
            norm_num [uniform,pack,QuantumSearchHybrid.flip,same,mem,RCLike.inner_apply,realTwo])
    _=1/2 := by rw [Finset.sum_sub_distrib]; simp [size]; norm_num

def reader (C : Finset X) (size : C.card=4) : Reader X ℂ where
  start := uniform C
  unit := normalized C size
  step _ := (Submodule.reflection (ℂ ∙ uniform C)).toLinearIsometry

theorem certain (C : Finset X) (size : C.card=4) (i : X) (hi : i∈C) :
    success (reader C size) 1 i=1 := by
  change ‖(Submodule.reflection (ℂ ∙ uniform C) (QuantumSearchHybrid.flip i (uniform C))) i‖^2=1
  rw [Submodule.reflection_singleton_apply,overlap C size i hi,normalized C size]
  norm_num [PiLp.smul_apply,uniform,QuantumSearchHybrid.flip,pack,hi]

def leading (x : Bits (n+2)) : Bits n := x ∘ Fin.castAdd 2

def extend (s : Bits n) : Bits 2 ↪ Bits (n+2) where
  toFun := Fin.append s
  inj' := by
    intro x y eq
    funext j
    simpa only [Fin.append_right] using congrFun eq (Fin.natAdd n j)

def cell (s : Bits n) := Finset.univ.map (extend s)

theorem cell_size (s : Bits n) : (cell s).card=4 := by simp [cell,Fintype.card_fun]

theorem covers (x : Bits (n+2)) : x∈cell (leading x) :=
  Finset.mem_map.mpr ⟨x ∘ Fin.natAdd n,Finset.mem_univ _,Fin.append_castAdd_natAdd⟩

theorem upper (n : ℕ) : ∃ code : Bits (n+2)→Bits n, ∃ r : Bits n→Reader (Bits (n+2)) ℂ,
    ∀x,success (r (code x)) 1 x=1 :=
  ⟨leading,fun s=>reader (cell s) (cell_size s),fun x=>certain _ _ x (covers x)⟩

theorem lower {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (n s : ℕ) (code : Bits (n+2)→Bits s) (r : Bits s→Reader (Bits (n+2)) K)
    (works : ∀x,success (r (code x)) 1 x=1) : n≤s := by
  have count := records code r works
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_add] at count
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  omega

end
end PhysicalPnp.QuantumSearchOne
