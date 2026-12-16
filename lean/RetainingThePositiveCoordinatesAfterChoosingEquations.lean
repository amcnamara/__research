import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Fintype.Pi

/-! All spaces are directions, in the coordinates of the current
comparison. K is the hidden condition, U the reference condition,
E keeps all sample ones fixed and F keeps the newly exposed ones
fixed. Sampling in F selects signs of U. -/
namespace TwoRankCharges
open Module
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

local notation "Space" => Submodule (ZMod 2) V

def d (A : Space) := finrank (ZMod 2) A

/-- Rank of the condition on a section of direction A. -/
def cost (K A : Space) := d A - d (A ⊓ K)

theorem cost_add (K A : Space) : cost K A + d (A ⊓ K) = d A :=
  Nat.sub_add_cancel (Submodule.finrank_mono inf_le_left)

theorem cost_sup (K A : Space) : cost K A + d K = d (A ⊔ K) := by
  have s : d (A ⊔ K) + d (A ⊓ K) = d A + d K :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  have := cost_add K A
  omega

theorem mono (K : Space) {A B : Space} (h : A ≤ B) : cost K A ≤ cost K B := by
  have a := cost_sup K A
  have b := cost_sup K B
  have c : d (A ⊔ K) ≤ d (B ⊔ K) := Submodule.finrank_mono (sup_le_sup h le_rfl)
  omega

/-- Imposing all remaining reference equations pays for at least
the entire original overlap, even if some were already fixed. -/
theorem original (K U F : Space) :
    cost K (F ⊓ U) + cost (U ⊔ K) ⊤ ≤ cost K ⊤ := by
  have a := cost_sup K U
  have b := cost_add (U ⊔ K) ⊤
  have c := cost_add K ⊤
  rw [top_inf_eq] at b c
  have h := mono K (show F ⊓ U ≤ U from inf_le_right)
  omega

/-- The allowed signs at the prescribed positive coordinates have
preimage, in F, a translate of this space. -/
def allowed (K U E F : Space) := (F ⊓ U) ⊔ (E ⊓ K)

omit [FiniteDimensional (ZMod 2) V] in
theorem compatible (K U E F : Space) (base z : V) :
    z - base ∈ allowed K U E F ↔
      ∃ w, z - w ∈ F ⊓ U ∧ w - base ∈ E ⊓ K := by
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp h
    have id : z = a + b + base := by rw [eq,sub_add_cancel]
    exact ⟨b + base, by rw [id,add_assoc,add_sub_cancel_right]; exact ha,
      by rw [add_sub_cancel_right]; exact hb⟩
  · rintro ⟨w,ha,hb⟩
    exact Submodule.mem_sup.mpr ⟨_,ha,_,hb,sub_add_sub_cancel _ _ _⟩

theorem effective (K U E F : Space) (h : E ≤ F)
    (pivots : (F ⊓ U) ⊔ E = F) :
    cost K (E ⊓ U) + d F = cost K E + d (allowed K U E F) := by
  have s : d ((F ⊓ U) ⊔ E) + d ((F ⊓ U) ⊓ E) = d (F ⊓ U) + d E :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  have t : d (allowed K U E F) + d ((F ⊓ U) ⊓ (E ⊓ K)) =
      d (F ⊓ U) + d (E ⊓ K) := Submodule.finrank_sup_add_finrank_inf_eq _ _
  have eq : F ⊓ U ⊓ E = E ⊓ U := by
    rw [inf_right_comm,inf_eq_right.mpr h]
  rw [pivots,eq] at s
  rw [← inf_assoc,eq] at t
  have a := cost_add K (E ⊓ U)
  have b := cost_add K E
  omega

omit [FiniteDimensional (ZMod 2) V] in
theorem count (A : Space) [Fintype ↥A] : Fintype.card ↥A = 2 ^ d A := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2)]
  simp only [ZMod.card,d]

theorem factor (K U E F : Space)
    [Fintype ↥F] [Fintype ↥(allowed K U E F)] (h : E ≤ F)
    (pivots : (F ⊓ U) ⊔ E = F) :
    Fintype.card ↥(allowed K U E F) * 2 ^ (cost K E - cost K (E ⊓ U))
      = Fintype.card ↥F := by
  have a := effective K U E F h pivots
  have b := mono K (show E ⊓ U ≤ E from inf_le_left)
  rw [count (allowed K U E F), count F, ← pow_add]
  congr 1
  omega

end
end TwoRankCharges

#print axioms TwoRankCharges.original
#print axioms TwoRankCharges.compatible
#print axioms TwoRankCharges.factor
