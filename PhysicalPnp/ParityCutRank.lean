import PhysicalPnp.ParityCutStates
import PhysicalPnp.ParityMinimumCore
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod

/-! The live messages of a binary parity cut form an affine copy of the
intersection of the prefix and suffix syndrome spaces. -/

namespace PhysicalPnp.ParityCutRank

open ParityCutStates (live)
open Module (finrank)

abbrev Space (n : ℕ) := Fin n→ZMod 2

def bit : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z≠0)
  left_inv := by decide
  right_inv := by decide

def word (n : ℕ) : (Fin n→Bool) ≃ Space n := Equiv.piCongrRight (fun _=>bit)

@[simp] theorem bit_false : bit false=0 := rfl
@[simp] theorem bit_true : bit true=1 := rfl
theorem bit_add (a b : Bool) : bit (a ^^ b)=bit a+bit b := by revert a b; decide

def columnMap (C : Fin t→Fin k→Bool) : Space t →ₗ[ZMod 2] Space k where
  toFun x j := ∑ i,x i * bit (C i j)
  map_add' x y := by ext j; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by ext j; simp [Finset.mul_sum,mul_assoc]

/-- This is the same column sum that the exact decoder evaluates on Booleans. -/
theorem syndrome_map (C : Fin t→Fin k→Bool) (x : Fin t→Bool) :
    word k (ParityMinimum.syndrome C x)=columnMap C (word t x) := by
  funext j
  change bit (ParityMinimum.syndrome C x j)=∑ i,bit (x i)*bit (C i j)
  induction t with
  | zero => simp [ParityMinimum.syndrome,ParityMinimum.zero]
  | succ t ih =>
    have tail := ih (Fin.tail C) (Fin.tail x)
    rw [Fin.sum_univ_succ]
    cases h : x 0 <;> simp only [ParityMinimum.syndrome,h,Bool.false_eq_true,if_false,if_true,ParityMinimum.add,
      bit_add,bit_false,bit_true,one_mul,zero_mul,zero_add,tail]
    all_goals rfl

variable (L : Space a→ₗ[ZMod 2] Space k) (R : Space b→ₗ[ZMod 2] Space k) (target : Space k)

theorem live_iff (s : Space k) :
    s∈live L (fun y=>target-R y) ↔ s∈(LinearMap.range L) ∧ target-s∈(LinearMap.range R) := by
  rw [ParityCutStates.mem_live]
  change (_ ∧ ∃ y,target-R y=s) ↔ _ ∧ ∃ y,R y=target-s
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y,hy⟩; exact ⟨y,by rw [←hy]; abel⟩
  · rintro ⟨y,hy⟩; exact ⟨y,by rw [hy]; abel⟩

noncomputable def intersectionEquiv (x : Space a) (y : Space b) (hit : L x+R y=target) :
    ↥((LinearMap.range L) ⊓ (LinearMap.range R) : Submodule (ZMod 2) (Space k)) ≃ ↥(live L (fun v=>target-R v)) where
  toFun d := ⟨L x+d.val, (live_iff L R target _).2 ⟨(LinearMap.range L).add_mem ⟨x,rfl⟩ d.property.1, by
    rw [←hit,show L x+R y-(L x+d.val)=R y-d.val by abel]
    exact (LinearMap.range R).sub_mem ⟨y,rfl⟩ d.property.2⟩⟩
  invFun s := ⟨s.val-L x,by
    obtain ⟨hl,hr⟩ := (live_iff L R target s.val).1 s.property
    refine ⟨(LinearMap.range L).sub_mem hl ⟨x,rfl⟩,?_⟩
    have translate (v : Space k) : v-L x=R y-(target-v) := by rw [←hit]; abel
    rw [translate s.val]
    exact (LinearMap.range R).sub_mem ⟨y,rfl⟩ hr⟩
  left_inv d := Subtype.ext (by dsimp; abel)
  right_inv s := Subtype.ext (by dsimp; abel)

noncomputable def cutRank := finrank (ZMod 2) (LinearMap.range L) + finrank (ZMod 2) (LinearMap.range R) -
  finrank (ZMod 2) ((LinearMap.range L) ⊔ (LinearMap.range R) : Submodule (ZMod 2) (Space k))

theorem cutRank_eq : cutRank L R = finrank (ZMod 2) ((LinearMap.range L) ⊓ (LinearMap.range R) : Submodule (ZMod 2) (Space k)) := by
  unfold cutRank
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K:=ZMod 2) (LinearMap.range L) (LinearMap.range R)
  omega

theorem live_count (hit : ∃ x y,L x+R y=target) :
    (live L (fun v=>target-R v)).card=2^(cutRank L R) := by
  classical
  obtain ⟨x,y,eq⟩ := hit
  rw [←Fintype.card_coe,Fintype.card_congr (intersectionEquiv L R target x y eq).symm,
    Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card,cutRank_eq]

theorem incompatible (miss : ¬∃ x y,L x+R y=target) :
    live L (fun v=>target-R v)=∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro s h
  obtain ⟨⟨x,hx⟩,y,hy⟩ := (ParityCutStates.mem_live ..).1 h
  exact miss ⟨x,y,by rw [hx,←hy]; abel⟩

theorem memory_bits (hit : ∃ x y,L x+R y=target)
    (send : Space a→Fin bits→Bool) (read : (Fin bits→Bool)→Space b→Bool)
    (ok : ∀ x y,read (send x) y=true ↔ L x=target-R y) : cutRank L R≤bits := by
  have h := ParityCutStates.memory_lower L (fun y=>target-R y) send read ok
  rw [ParityCutStates.message_count,live_count L R target hit] at h
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 ((Nat.le_add_right ..).trans h)

end PhysicalPnp.ParityCutRank
