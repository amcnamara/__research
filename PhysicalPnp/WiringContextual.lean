import PhysicalPnp.WiringContextualBoard
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! An exact rational representation of the CEGA 18 rays from equations
(1)–(9) of https://arxiv.org/pdf/quant-ph/9706009 . For an unnormalized
integer ray v the matrix is v vᵀ divided by its squared Euclidean norm.
Only projectors belonging to a common row need to commute. -/
namespace PhysicalPnp.WiringContextual

open SharingCircle (Triple)
abbrev Mat := Matrix (Fin 4) (Fin 4) ℚ

def vector : Ray → Fin 4 → ℚ := ![
  ![0,0,0,1], ![0,0,1,0], ![1,1,0,0], ![1,-1,0,0],
  ![0,1,0,0], ![1,0,1,0], ![1,0,-1,0], ![1,-1,1,-1],
  ![1,-1,-1,1], ![0,0,1,1], ![1,1,1,1], ![0,1,0,-1],
  ![1,0,0,1], ![1,0,0,-1], ![0,1,-1,0], ![1,1,-1,1],
  ![1,1,1,-1], ![-1,1,1,1]]

def inverseNorm : Ray → ℚ := ![
  1,1,1/2,1/2,1,1/2,1/2,1/4,1/4,1/2,1/4,1/2,1/2,1/2,1/2,1/4,1/4,1/4]

def dot (r s : Ray) : ℚ := ∑ i,vector r i*vector s i
def rayProjector (r : Ray) : Mat := fun i j => inverseNorm r*vector r i*vector r j

theorem normalized : ∀ r, inverseNorm r*dot r r=1 := by decide +kernel
theorem perpendicular : ∀ (c : Base) (i j : Fin 4), i≠j → dot (basis c i) (basis c j)=0 := by
  decide +kernel

private theorem mul_entry (r s : Ray) (i j : Fin 4) :
    (rayProjector r*rayProjector s) i j =
      (inverseNorm r*vector r i)*(inverseNorm s*vector s j)*dot r s := by
  simp only [Matrix.mul_apply,rayProjector,dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem ray_idempotent (r : Ray) : rayProjector r*rayProjector r=rayProjector r := by
  ext i j
  rw [mul_entry]
  change _=inverseNorm r*vector r i*vector r j
  linear_combination (inverseNorm r*vector r i*vector r j)*(normalized r)

theorem ray_hermitian (r : Ray) : (rayProjector r).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [rayProjector]
  ring

private theorem basis_mul (c : Base) (i j : Fin 4) :
    rayProjector (basis c i)*rayProjector (basis c j) = if i=j then rayProjector (basis c i) else 0 := by
  by_cases eq : i=j
  · subst j; simp [ray_idempotent]
  · rw [if_neg eq]
    ext a b
    rw [mul_entry,perpendicular c i j eq,mul_zero,Matrix.zero_apply]

theorem resolution : ∀ c : Base, rayProjector (basis c 0)+rayProjector (basis c 1)+
    rayProjector (basis c 2)+rayProjector (basis c 3)=1 := by decide +kernel

def projector : Site → Mat
  | .inl r => rayProjector r
  | .inr (.inl (c,false)) => rayProjector (basis c 0)+rayProjector (basis c 1)
  | .inr (.inl (c,true)) => rayProjector (basis c 2)+rayProjector (basis c 3)
  | .inr (.inr i) => if i=0 then 1 else 0

theorem idempotent (s : Site) : projector s*projector s=projector s := by
  rcases s with r|(⟨c,b⟩|i)
  · exact ray_idempotent r
  · cases b <;> simp (disch := decide) [projector,add_mul,mul_add,basis_mul]
  · by_cases h:i=0 <;> simp [projector,h]

theorem hermitian (s : Site) : (projector s).IsHermitian := by
  rcases s with r|(⟨c,b⟩|i)
  · exact ray_hermitian r
  · cases b <;> exact (ray_hermitian _).add (ray_hermitian _)
  · by_cases h:i=0 <;> simp [projector,h,Matrix.isHermitian_one,Matrix.isHermitian_zero]

theorem partition (t : Triple Site) (mem : t∈board) :
    projector t.a+projector t.b+projector t.c=1 := by
  rcases List.mem_append.mp mem with anchor|group
  · simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at anchor
    rcases anchor with rfl|rfl|rfl <;> simp [fixed,projector]
  · obtain ⟨c,_,h⟩ := List.mem_flatMap.mp group
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;>
      simp only [atom,half,fixed,projector,show (1:Fin 4)≠0 by decide,if_false,add_zero] <;>
      rw [←resolution c] <;> abel

theorem orthogonal (t : Triple Site) (mem : t∈board) :
    projector t.a*projector t.b=0 ∧ projector t.a*projector t.c=0 ∧ projector t.b*projector t.c=0 := by
  rcases List.mem_append.mp mem with anchor|group
  · simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at anchor
    rcases anchor with rfl|rfl|rfl <;> simp [fixed,projector]
  · obtain ⟨c,_,h⟩ := List.mem_flatMap.mp group
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> simp (disch := decide) [atom,half,fixed,projector,mul_add,add_mul,basis_mul]

end PhysicalPnp.WiringContextual
