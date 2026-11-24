import PhysicalPnp.PermutationPrimitiveWave
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection

/-! A projective measurement of primitive permutation frequencies on a
coherent controlled state. A finite ancilla may be arbitrarily entangled
with the control and site and remains untouched by the permutation. -/
namespace PhysicalPnp.PrimitiveSignal

open Equiv Equiv.Perm
open scoped InnerProductSpace
noncomputable section

abbrev State (A V R : Type*) [Fintype A] [Fintype V] [Fintype R] := EuclideanSpace ℂ (A × V × R)

variable {A V R : Type*} [Fintype A] [Fintype V] [Fintype R]

def joint (q : A → Perm V) : Perm (A × V × R) :=
  PermutationPrimitiveWave.controlled (fun a => (q a).prodCongr (Equiv.refl R))

def modes (q : A → Perm V) (z : ℂ) : Submodule ℂ (State A V R) where
  carrier := {φ | ∀ a v r, φ (a,q a v,r)=z*φ (a,v,r)}
  zero_mem' := by intro a v r; simp
  add_mem' := by
    intro f g hf hg a v r
    change f (a,q a v,r)+g (a,q a v,r)=z*(f (a,v,r)+g (a,v,r))
    rw [hf,hg,mul_add]
  smul_mem' := by
    intro c f hf a v r
    change c*f (a,q a v,r)=z*(c*f (a,v,r))
    rw [hf]; ring

theorem modes_iff (q : A → Perm V) (z : ℂ) (φ : State A V R) :
    φ∈modes q z ↔ PermutationPrimitiveWave.IsWave (joint q) z (fun x => φ x) :=
  ⟨fun h ⟨a,v,r⟩ => h a v r,fun h a v r => h (a,v,r)⟩

/-- Accept every primitive frequency simultaneously, including all vectors
in each degenerate eigenspace and their coherent superpositions. -/
def allPrimitive (q : A → Perm V) : Submodule ℂ (State A V R) :=
  ⨆ z : {z : ℂ // IsPrimitiveRoot z (Fintype.card V)}, modes q z.val

theorem modes_le_all (q : A → Perm V) (z : ℂ) (primitive : IsPrimitiveRoot z (Fintype.card V)) :
    modes q z ≤ (allPrimitive q : Submodule ℂ (State A V R)) :=
  le_iSup (fun u : {z : ℂ // IsPrimitiveRoot z (Fintype.card V)} => modes q u.val) ⟨z,primitive⟩

def supported (S : Finset A) : Submodule ℂ (State A V R) where
  carrier := {φ | ∀ a, a∉S → ∀ v r, φ (a,v,r)=0}
  zero_mem' := by intro a _ v r; rfl
  add_mem' := by
    intro f g hf hg a outside v r
    change f (a,v,r)+g (a,v,r)=0
    rw [hf a outside,hg a outside,add_zero]
  smul_mem' := by
    intro c f hf a outside v r
    change c*f (a,v,r)=0
    rw [hf a outside,mul_zero]

theorem all_le_supported (q : A → Perm V) (S : Finset A)
    (detect : ∀ a, (q a).IsCycleOn Set.univ → a∈S) :
    allPrimitive q ≤ (supported S : Submodule ℂ (State A V R)) := by
  apply iSup_le
  intro z φ hφ a outside v r
  by_contra nz
  have wave : PermutationPrimitiveWave.IsWave (q a) z.val (fun x => φ (a,x,r)) :=
    fun x => hφ a x r
  exact outside (detect a (PermutationPrimitiveWave.cycle_of_present (q a) z.val z.property
    ⟨_,⟨v,nz⟩,wave⟩))

def sectorWeight (ψ : State A V R) (a : A) : ℝ := ∑ v,∑ r,‖ψ (a,v,r)‖^2

theorem sum_sectors (ψ : State A V R) : ∑ a, sectorWeight ψ a = ‖ψ‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun a _ => (Fintype.sum_prod_type (fun y : V × R => ‖ψ (a,y)‖^2)).symm)

def keep (S : Finset A) (ψ : State A V R) : State A V R := by
  classical
  exact (WithLp.equiv 2 _).symm (fun x => if x.1 ∈ S then ψ x else 0)

theorem kept_norm (S : Finset A) (ψ : State A V R) : ‖keep S ψ‖^2 = ∑ a∈S,sectorWeight ψ a := by
  classical
  calc
    _ = ∑ a : A, if a∈S then sectorWeight ψ a else 0 := by
      rw [←sum_sectors]
      apply Finset.sum_congr rfl
      intro a _
      by_cases yes : a∈S <;> simp [sectorWeight,keep,yes]
    _ = _ := by simp

private theorem discarded_orth (S : Finset A) (T : Submodule ℂ (State A V R))
    (inside : T≤supported S) (ψ : State A V R) : ψ-keep S ψ ∈ Tᗮ := by
  classical
  intro φ hφ
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  rintro ⟨a,v,r⟩ _
  change ⟪φ (a,v,r), ψ (a,v,r)-(keep S ψ) (a,v,r)⟫_ℂ = 0
  by_cases yes : a∈S
  · simp [keep,yes]
  · simp [(inside hφ) a yes v r]

/-- For a unit input this squared projection norm is the Born probability
of accepting the whole subspace. -/
def lineWeight (T : Submodule ℂ (State A V R)) (ψ : State A V R) : ℝ :=
  ‖T.orthogonalProjection ψ‖^2

theorem support_bound (S : Finset A) (T : Submodule ℂ (State A V R))
    (inside : T≤supported S) (ψ : State A V R) : lineWeight T ψ ≤ ∑ a∈S,sectorWeight ψ a := by
  have zero := Submodule.orthogonalProjection_eq_zero_iff.mpr (discarded_orth S T inside ψ)
  rw [map_sub,sub_eq_zero] at zero
  rw [lineWeight,zero,←kept_norm]
  calc ‖T.orthogonalProjection (keep S ψ)‖^2 ≤
      ‖T.orthogonalProjection (keep S ψ)‖^2 + ‖Tᗮ.orthogonalProjection (keep S ψ)‖^2 :=
        le_add_of_nonneg_right (sq_nonneg _)
    _ = ‖keep S ψ‖^2 := (Submodule.norm_sq_eq_add_norm_sq_projection _ T).symm

theorem primitive_bound (q : A → Perm V) (S : Finset A)
    (detect : ∀ a,(q a).IsCycleOn Set.univ → a∈S) (ψ : State A V R) :
    lineWeight (allPrimitive q) ψ ≤ ∑ a∈S,sectorWeight ψ a :=
  support_bound S _ (all_le_supported q S detect) ψ

theorem root_bound (q : A → Perm V) (z : ℂ) (primitive : IsPrimitiveRoot z (Fintype.card V))
    (S : Finset A) (detect : ∀ a,(q a).IsCycleOn Set.univ → a∈S) (ψ : State A V R) :
    lineWeight (modes q z) ψ ≤ ∑ a∈S,sectorWeight ψ a :=
  support_bound S _ ((modes_le_all q z primitive).trans (all_le_supported q S detect)) ψ

theorem overlap_le_weight (T : Submodule ℂ (State A V R)) (φ ψ : State A V R)
    (mem : φ∈T) (unit : ‖φ‖=1) : ‖⟪φ,ψ⟫_ℂ‖^2 ≤ lineWeight T ψ := by
  let v : T := ⟨φ,mem⟩
  have bound := norm_inner_le_norm (𝕜:=ℂ) (E:=T) v (T.orthogonalProjection ψ)
  have one : ‖v‖=1 := unit
  rw [one,one_mul] at bound
  rw [←T.inner_orthogonalProjection_eq_of_mem_left v ψ]
  exact pow_le_pow_left₀ (norm_nonneg _) bound 2

theorem overlap_bound (q : A → Perm V) (z : ℂ) (primitive : IsPrimitiveRoot z (Fintype.card V))
    (S : Finset A) (detect : ∀ a,(q a).IsCycleOn Set.univ → a∈S)
    (φ ψ : State A V R) (wave : PermutationPrimitiveWave.IsWave (joint q) z (fun x => φ x)) (unit : ‖φ‖=1) :
    ‖⟪φ,ψ⟫_ℂ‖^2 ≤ ∑ a∈S,sectorWeight ψ a :=
  (overlap_le_weight (modes q z) φ ψ ((modes_iff q z φ).2 wave) unit).trans (root_bound q z primitive S detect ψ)

end
end PhysicalPnp.PrimitiveSignal
