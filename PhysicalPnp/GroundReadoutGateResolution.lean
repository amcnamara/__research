import PhysicalPnp.GroundReadoutGateCorruption
import PhysicalPnp.GroundReadoutTernaryCube

/-! Resolve one majority-closed observation on a uniform ternary cube.
The same answer is certified for every member and for every one-block
fault at an unrevealed site of its final subcube. -/

namespace PhysicalPnp.GroundReadoutGateResolution

open GroundReadoutTernaryCube
open GroundReadoutGateSoundLower (Row Closed criticalWord)
open GroundReadoutGateCorruption (fault)

def Uniform (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R] (c : Cube b) : Prop :=
  ∃ answer : Bool, (∀ w∈members c, decide (R (criticalWord sign w))=answer) ∧
    ∀ w∈members c, ∀ i∈c.free, decide (R (fault sign w i))=answer

structure Points (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R] (c : Cube b) where
  piece : TernaryWord b→Cube b
  belongs : ∀ w∈members c, w∈members (piece w)
  inside : ∀ w∈members c, members (piece w)⊆members c
  free_subset : ∀ w∈members c, (piece w).free⊆c.free
  constant : ∀ w∈members c, ∀ v∈members (piece w), piece v=piece w
  response : ∀ w∈members c, Uniform sign R (piece w)
  cost : ∑ w∈members c, (c.free.card-(piece w).free.card) ≤ 18*(members c).card

structure Resolution (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R] (c : Cube b) where
  parts : Finset (Cube b)
  inside : ∀ d∈parts, members d⊆members c
  free_subset : ∀ d∈parts, d.free⊆c.free
  cover : ∀ w∈members c, ∃! d, d∈parts ∧ w∈members d
  response : ∀ d∈parts, Uniform sign R d
  sum_parts : ∀ f : TernaryWord b→ℕ, (∑ d∈parts, ∑ w∈members d, f w)=∑ w∈members c, f w
  cost : ∑ d∈parts, (members d).card*(c.free.card-d.free.card) ≤ 18*(members c).card

def Points.toResolution {sign : Fin b→Bool} {R : Row b→Prop} [DecidablePred R] {c : Cube b}
    (p : Points sign R c) : Resolution sign R c := by
  classical
  let cells := (members c).image p.piece
  have here (w) (hw : w∈members c) : p.piece w∈cells := Finset.mem_image_of_mem _ hw
  have fiber (d) (hd : d∈cells) : (members c).filter (fun w => p.piece w=d)=members d := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hd
    ext v
    constructor
    · intro mem
      obtain ⟨hv,e⟩ := Finset.mem_filter.mp mem
      exact e ▸ p.belongs v hv
    · intro hv
      exact Finset.mem_filter.mpr ⟨p.inside u hu hv,p.constant u hu v hv⟩
  refine ⟨cells,?_,?_,?_,?_,?_,?_⟩
  · intro d hd; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hd; exact p.inside w hw
  · intro d hd; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hd; exact p.free_subset w hw
  · intro w hw
    refine ⟨p.piece w,⟨here w hw,p.belongs w hw⟩,?_⟩
    rintro d ⟨hd,m⟩
    rw [← fiber d hd] at m
    exact (Finset.mem_filter.mp m).2.symm
  · intro d hd; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hd; exact p.response w hw
  · intro f
    rw [← Finset.sum_fiberwise_of_maps_to here f]
    exact Finset.sum_congr rfl fun d hd => by rw [fiber d hd]
  · calc
      _ = ∑ d∈cells, ∑ _w∈(members c).filter (fun w=> p.piece w=d), (c.free.card-d.free.card) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [fiber d hd]; simp
      _ = ∑ w∈members c, (c.free.card-(p.piece w).free.card) :=
        Finset.sum_fiberwise_of_maps_to' here (fun d=>c.free.card-d.free.card)
      _ ≤ _ := p.cost

private def terminal {sign : Fin b→Bool} {R : Row b→Prop} [DecidablePred R]
    (c : Cube b) (h : Uniform sign R c) : Points sign R c where
  piece _ := c
  belongs _ hw := hw
  inside _ _ := Finset.Subset.rfl
  free_subset _ _ := Finset.Subset.rfl
  constant _ _ _ _ := rfl
  response _ _ := h
  cost := by simp

private theorem uniform_yes (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R]
    (closed : Closed R) (c : Cube b) (yes : ∀ w∈members c, R (criticalWord sign w)) : Uniform sign R c := by
  refine ⟨true,fun w hw => decide_eq_true (yes w hw),?_⟩
  intro w hw i hi
  apply decide_eq_true
  by_contra lost
  obtain ⟨v,apart,no⟩ := GroundReadoutGateCorruption.loss_neighbor sign R closed w i (yes w hw) lost
  apply no (yes v _)
  apply (mem_members c v).mpr
  intro j fixed
  have off : j≠i := fun eq => fixed (eq ▸ hi)
  exact (apart.2 j off).symm.trans (((mem_members c w).mp hw) j fixed)

private theorem zero_sites (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R]
    (c : Cube b) (empty : ¬ Nonempty (Fin b)) : Uniform sign R c := by
  refine ⟨decide (R (criticalWord sign c.base)),?_,?_⟩
  · intro w _
    have same : w=c.base := funext fun i => (empty ⟨i⟩).elim
    rw [same]
  · intro _ _ i _; exact (empty ⟨i⟩).elim

end PhysicalPnp.GroundReadoutGateResolution
