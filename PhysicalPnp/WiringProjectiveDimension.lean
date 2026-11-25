import PhysicalPnp.WiringProjectiveTwo
import PhysicalPnp.WiringContextualRing
import PhysicalPnp.SingleRailTapeWriter
import Mathlib.Data.Complex.Basic

/-! Projection feasibility in dimension two faithfully represents the
Boolean decision on every compiled ring. In dimension four a particular
ordinary unsatisfiable ring admits exact projective measurements. -/
namespace PhysicalPnp.WiringProjective
open SharingCircle (Order rot)

/-- A single projection per data wire, shared across all occurrences. -/
def Resolves (A : Type*) [Ring A] [StarRing A] (e p : Order n) : Prop :=
  ∃ X : Fin n→A,(∀i,IsProjection (X i)) ∧ WiringNinePhase.Affine A e p X

theorem classical_resolution (A : Type*) [Ring A] [StarRing A] (e p : Order n)
    (x : Fin n→Bool) (ok : SharingCircle.Reduced e p x) : Resolves A e p := by
  refine ⟨fun i=>if x i then 1 else 0,?_,?_⟩
  · intro i;cases h:x i <;> simp [h,zero,one]
  · intro i
    have eqn := ok i
    cases a : x i <;> cases b : x (e i) <;> cases c : x (p i) <;> simp_all

theorem two_iff (K : Type*) [Field K] [CharZero K] [StarRing K] (e p : Order n) :
    Resolves (Two.Mat K) e p ↔ HistoryCNF.BinarySAT (SharingCircle.word e p) := by
  rw [SharingCircle.word_iff]
  constructor
  · rintro ⟨X,proj,rows⟩
    exact Two.recovered e p X (fun i=>(proj i).1) rows
  · rintro ⟨x,h⟩
    exact classical_resolution _ _ _ x h

theorem compiled_two (K : Type*) [Field K] [CharZero K] [StarRing K] (w : Word) :
    Resolves (Two.Mat K) (rot (SingleRailSAT.stations w)) (SingleRailSAT.program w) ↔
      HistoryCNF.BinarySAT (SingleRailSAT.file w) := by
  rw [SingleRailSAT.file_eq,two_iff]

theorem mounted_two_iff (K : Type*) [Field K] [CharZero K] [StarRing K] :
    (∃D : Language,InP D ∧ ∀w,D (SingleRailSAT.file w)=true ↔
      Resolves (Two.Mat K) (rot (SingleRailSAT.stations w)) (SingleRailSAT.program w)) ↔ PEqualsNP := by
  simpa only [compiled_two] using SingleRailSAT.mounted_iff

namespace Dimension
open WiringContextual (Mat)
open WiringContextual.Ring (source sites values models false_file)

abbrev ComplexMat := Matrix (Fin 4) (Fin 4) ℂ
noncomputable def embed : Mat →+* ComplexMat := (Rat.castHom ℂ).mapMatrix

theorem embed_projection (P : Mat) (h : IsProjection P) : IsProjection (embed P) := by
  refine ⟨by rw [←map_mul,h.1],?_⟩
  have symm := Moments.transpose_of h
  ext i j
  change star ((P j i:ℚ):ℂ)=((P i j:ℚ):ℂ)
  have swapped : P j i=P i j := congrArg (fun A:Mat=>A i j) symm
  simp [swapped]

theorem four_resolves : Resolves ComplexMat (rot sites) (SingleRailSAT.program source) := by
  refine ⟨fun i=>embed (values i),fun i=>embed_projection _ (models.1 i),?_⟩
  intro i
  rw [←map_add,←map_add,models.2 i,map_one]

theorem two_four : (¬Resolves (Two.Mat ℂ) (rot sites) (SingleRailSAT.program source)) ∧
    Resolves ComplexMat (rot sites) (SingleRailSAT.program source) :=
  ⟨fun h=>false_file ((compiled_two ℂ source).mp h),four_resolves⟩

end Dimension
end PhysicalPnp.WiringProjective
