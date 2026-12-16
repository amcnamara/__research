import RetainingThePositiveCoordinatesAfterChoosingEquations

/-! The exceptional graph block is used twice, with different signs.
A colouring gives the overlap outside that block.  Replacing the
whole block by ones keeps the same cost and the same directions
for the calculation on the remaining bits. -/

namespace BlockOverlap
open Module TwoRankCharges
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]
local notation "Space" => Submodule (ZMod 2) V

/-- F fixes the exceptional coordinates. A may be the whole domain
or just the changes preserving the recorded positive answers. -/
theorem move (K A F : Space) (unchanged : cost K (A ⊓ F) = cost K A)
    {x z : V} (agree : z - x ∈ A) :
    ∃ y, z - y ∈ F ∧ y - x ∈ A ⊓ K := by
  have h₁ := cost_sup K (A ⊓ F)
  have h₂ := cost_sup K A
  have eq : (A ⊓ F) ⊔ K = A ⊔ K :=
    Submodule.eq_of_le_of_finrank_eq (sup_le_sup inf_le_left le_rfl)
      (show d ((A ⊓ F) ⊔ K) = d (A ⊔ K) by omega)
  have covers : z - x ∈ (A ⊓ F) ⊔ K := by
    rw [eq]
    exact (show A ≤ A ⊔ K from le_sup_left) agree
  obtain ⟨a, ha, k, hk, total⟩ := Submodule.mem_sup.mp covers
  have ka : k ∈ A := by
    have h := A.sub_mem agree (show a ∈ A from ha.1)
    rwa [← total, add_sub_cancel_left] at h
  refine ⟨k + x, ?_, ?_⟩
  · rw [← sub_sub, sub_right_comm, ← total, add_sub_cancel_right]
    exact ha.2
  · rw [add_sub_cancel_right]
    exact ⟨ka, hk⟩

omit [FiniteDimensional (ZMod 2) V] in
/-- Fix a point y of the hidden section over a particular block
setting. Moving inside the section at that same setting is exactly
movement in the indicated direction, regardless of the setting. -/
theorem slice (K F : Space) {x z y : V} (hy : y - x ∈ K)
    (hz : z - y ∈ F) (w : V) :
    w - x ∈ K ∧ z - w ∈ F ↔ w - y ∈ F ⊓ K := by
  constructor
  · rintro ⟨hw,ha⟩
    constructor
    · simpa only [sub_sub_sub_cancel_left] using F.sub_mem hz ha
    · simpa only [sub_sub_sub_cancel_right] using K.sub_mem hw hy
  · rintro ⟨hf,hk⟩
    constructor
    · simpa only [sub_add_sub_cancel] using K.add_mem hk hy
    · simpa only [sub_sub_sub_cancel_right] using F.sub_mem hz hf

/-- t counts common forms *outside* the exceptional block. It
can be positive even when K and U share no form in the full space. -/
def overlap (K U F : Space) := d F - d ((F ⊓ K) ⊔ (F ⊓ U))

theorem conservation (K U F : Space) :
    cost K (F ⊓ U) + overlap K U F = cost K F := by
  have a := cost_add K F
  have b := cost_add K (F ⊓ U)
  have h : d ((F ⊓ K) ⊔ (F ⊓ U)) + d ((F ⊓ K) ⊓ (F ⊓ U)) =
      d (F ⊓ K) + d (F ⊓ U) := Submodule.finrank_sup_add_finrank_inf_eq _ _
  have collapse : (F ⊓ K) ⊓ (F ⊓ U) = (F ⊓ U) ⊓ K := by
    rw [inf_right_comm, inf_eq_right.mpr (inf_le_left : F ⊓ U ≤ F)]
  rw [collapse] at h
  have inside : d ((F ⊓ K) ⊔ (F ⊓ U)) ≤ d F :=
    Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  unfold overlap
  omega

/-- One comparison with an arbitrarily bad block assignment, then
one *different* assignment preserving the positive evidence. Extra
freezings during the scan cost no extra rank. -/
theorem spend (K U E F R : Space) (full : cost K (⊤ ⊓ F) = cost K ⊤)
    (ones : cost K (E ⊓ F) = cost K E) {x z : V} (agree : z - x ∈ E) :
    (∀ c, ∃ y, c - y ∈ F ∧ y - x ∈ K) ∧
    (∃ y, z - y ∈ F ∧ y - x ∈ E ⊓ K) ∧
    cost K (R ⊓ (F ⊓ U)) + overlap K U F ≤ cost K ⊤ := by
  refine ⟨?_, move K E F ones agree, ?_⟩
  · intro c
    obtain ⟨y,a,b⟩ := move K ⊤ F full (show c - x ∈ (⊤ : Space) from trivial)
    exact ⟨y,a,b.2⟩
  · have h := mono K (show R ⊓ (F ⊓ U) ≤ F ⊓ U from inf_le_right)
    have t := conservation K U F
    rw [top_inf_eq] at full
    omega

end
end BlockOverlap

#print axioms BlockOverlap.spend
#print axioms BlockOverlap.slice
