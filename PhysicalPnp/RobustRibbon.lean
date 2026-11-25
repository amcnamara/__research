import PhysicalPnp.CubeFaceZero
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Exact closed-radius robustness of a scalar trace extended to a three-component
field. Two samples on the first axis bracket every joint continuous perturbation.
They may occur in either order. -/

namespace PhysicalPnp.RobustRibbon

open CubeFaceZero

abbrev Interval := Set.Icc (0 : ℝ) 1

def field (f : Interval → ℝ) (x : Cube 3) : Fin 3 → ℝ :=
  ![f (coordinate x 0), 2 * x.1 1 - 1, 2 * x.1 2 - 1]

theorem continuous_field {f : Interval → ℝ} (hf : Continuous f) : Continuous (field f) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf.comp (continuous_coordinate 0)
  · exact (continuous_const.mul ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val)).sub continuous_const
  · exact (continuous_const.mul ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)).sub continuous_const

def mix (a b t : Interval) : Interval :=
  ⟨(1 - t.val) * a.val + t.val * b.val, by
    have u := sub_nonneg.mpr t.2.2
    constructor
    · exact add_nonneg (mul_nonneg u a.2.1) (mul_nonneg t.2.1 b.2.1)
    · calc
        _ ≤ (1 - t.val) * 1 + t.val * 1 := add_le_add (mul_le_mul_of_nonneg_left a.2.2 u)
          (mul_le_mul_of_nonneg_left b.2.2 t.2.1)
        _ = 1 := by ring⟩

def slab (a b : Interval) (x : Cube 3) : Cube 3 :=
  let w := mix a b (coordinate x 0)
  ⟨![w.val, x.1 1, x.1 2], by
    constructor <;> intro i <;> fin_cases i
    · exact w.2.1
    · exact x.2.1 1
    · exact x.2.1 2
    · exact w.2.2
    · exact x.2.2 1
    · exact x.2.2 2⟩

theorem continuous_slab (a b : Interval) : Continuous (slab a b) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun x : Cube 3 => (1 - x.1 0) * a.val + x.1 0 * b.val)
    have hx : Continuous (fun x : Cube 3 => x.val 0) := (continuous_apply 0).comp continuous_subtype_val
    exact ((continuous_const.sub hx).mul continuous_const).add (hx.mul continuous_const)
  · change Continuous (fun x : Cube 3 => x.val 1)
    exact (continuous_apply (1 : Fin 3)).comp continuous_subtype_val
  · change Continuous (fun x : Cube 3 => x.val 2)
    exact (continuous_apply (2 : Fin 3)).comp continuous_subtype_val

private theorem first_face (a b : Interval) (x : Cube 3) :
    (x.1 0 = 0 → coordinate (slab a b x) 0 = a) ∧
    (x.1 0 = 1 → coordinate (slab a b x) 0 = b) := by
  constructor <;> intro h <;> apply Subtype.ext <;>
    change (1 - x.1 0) * a.val + x.1 0 * b.val = _ <;> simp [h]

/-- Two opposite scalar extremes suffice even when the perturbation couples
all three components and varies inside the slab. -/
theorem root_in_slab (f : Interval → ℝ) {α : ℝ} (top : α ≤ 1)
    (a b : Interval) (low : f a ≤ -α) (high : α ≤ f b)
    (g : Cube 3 → Fin 3 → ℝ) (hg : Continuous g) (near : Within α g (field f)) :
    ∃ x, g (slab a b x) = 0 := by
  apply face_zero (fun x => g (slab a b x)) (hg.comp (continuous_slab a b))
    (by
      intro x i hi
      have err := (abs_le.mp (near (slab a b x) i)).2
      fin_cases i
      · change g (slab a b x) 0 - f (coordinate (slab a b x) 0) ≤ α at err
        rw [(first_face a b x).1 hi] at err
        change g (slab a b x) 0 ≤ 0
        linarith
      · change g (slab a b x) 1 - (2 * x.1 1 - 1) ≤ α at err
        change x.1 1 = 0 at hi
        change g (slab a b x) 1 ≤ 0
        linarith
      · change g (slab a b x) 2 - (2 * x.1 2 - 1) ≤ α at err
        change x.1 2 = 0 at hi
        change g (slab a b x) 2 ≤ 0
        linarith)
    (by
      intro x i hi
      have err := (abs_le.mp (near (slab a b x) i)).1
      fin_cases i
      · change -α ≤ g (slab a b x) 0 - f (coordinate (slab a b x) 0) at err
        rw [(first_face a b x).2 hi] at err
        change 0 ≤ g (slab a b x) 0
        linarith
      · change -α ≤ g (slab a b x) 1 - (2 * x.1 1 - 1) at err
        change x.1 1 = 1 at hi
        change 0 ≤ g (slab a b x) 1
        linarith
      · change -α ≤ g (slab a b x) 2 - (2 * x.1 2 - 1) at err
        change x.1 2 = 1 at hi
        change 0 ≤ g (slab a b x) 2
        linarith)


theorem robust_of_extremes (f : Interval → ℝ) {α : ℝ} (top : α ≤ 1)
    (a b : Interval) (low : f a ≤ -α) (high : α ≤ f b) : Robust α (field f) := by
  intro g hg near
  obtain ⟨x,zero⟩ := root_in_slab f top a b low high g hg near
  exact ⟨slab a b x, zero⟩

private theorem shift {f : Interval → ℝ} {α δ : ℝ} (hδ : |δ| ≤ α) :
    Within α (field (fun t => f t + δ)) (field f) := by
  intro x i
  have nonneg := (abs_nonneg δ).trans hδ
  fin_cases i
  · change |f (coordinate x 0) + δ - f (coordinate x 0)| ≤ α
    simpa using hδ
  · simpa [field] using nonneg
  · simpa [field] using nonneg

theorem robust_iff (f : Interval → ℝ) (hf : Continuous f) {α : ℝ} (nonneg : 0 ≤ α)
    (top : α ≤ 1) : Robust α (field f) ↔ (∃ a, f a ≤ -α) ∧ (∃ b, α ≤ f b) := by
  constructor
  · intro robust
    have roots (δ : ℝ) (hδ : |δ| ≤ α) := robust (field (fun t => f t + δ))
      (continuous_field (hf.add continuous_const)) (shift hδ)
    obtain ⟨x, hx⟩ := roots α (le_of_eq (abs_of_nonneg nonneg))
    obtain ⟨y, hy⟩ := roots (-α) (by simp [abs_of_nonneg nonneg])
    have low : f (coordinate x 0) + α = 0 := congrFun hx 0
    have high : f (coordinate y 0) + -α = 0 := congrFun hy 0
    exact ⟨⟨coordinate x 0, by linarith⟩, ⟨coordinate y 0, by linarith⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact robust_of_extremes f top a b ha hb

end PhysicalPnp.RobustRibbon
