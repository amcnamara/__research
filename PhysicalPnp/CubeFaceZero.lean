import PhysicalPnp.KuhnCubeFixedPoint
import Mathlib.Tactic.Linarith

/-! A vector of face signs forces a simultaneous zero on a closed unit cube.
The perturbation may mix all coordinates. -/

namespace PhysicalPnp.CubeFaceZero

abbrev Cube (n : ℕ) := ↥(@Kuhn.unit_cube n)

def coordinate (x : Cube n) (i : Fin n) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 i, x.2.1 i, x.2.2 i⟩

theorem continuous_coordinate (i : Fin n) : Continuous (fun x : Cube n => coordinate x i) :=
  ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

/-- On a lower face the corresponding component points down, and on an upper
face it points up. Projecting a step against the field back into the cube
converts this sign condition into a fixed-point problem. -/
theorem face_zero (g : Cube n → Fin n → ℝ) (hg : Continuous g)
    (lower : ∀ x i, x.1 i = 0 → g x i ≤ 0)
    (upper : ∀ x i, x.1 i = 1 → 0 ≤ g x i) : ∃ x, g x = 0 := by
  let update (x : Cube n) (i : Fin n) := max 0 (min 1 (x.1 i - g x i))
  have inside (x : Cube n) : update x ∈ @Kuhn.unit_cube n :=
    ⟨fun _ => le_max_left .., fun _ => max_le zero_le_one (min_le_left ..)⟩
  have hu : Continuous update := by
    apply continuous_pi
    intro i
    change Continuous (fun x : Cube n => max 0 (min 1 (x.val i - g x i)))
    have hx : Continuous (fun x : Cube n => x.val i) := (continuous_apply i).comp continuous_subtype_val
    have hi : Continuous (fun x : Cube n => g x i) := (continuous_apply i).comp hg
    exact continuous_const.max (continuous_const.min (hx.sub hi))
  let step : C(Cube n, Cube n) := ⟨fun x => ⟨update x, inside x⟩, hu.subtype_mk inside⟩
  obtain ⟨x, hx⟩ := Kuhn.fixed_point_unit_cube step
  refine ⟨x, funext fun i => ?_⟩
  have fixed : update x i = x.1 i := congrArg (fun u : Cube n => u.1 i) hx
  change g x i = 0
  rcases lt_trichotomy (g x i) 0 with neg | zero | pos
  · have lt : x.1 i < 1 := lt_of_le_of_ne (x.2.2 i) (fun h => not_lt_of_ge (upper x i h) neg)
    have bigger : x.1 i < min 1 (x.1 i - g x i) := lt_min lt (by linarith)
    exact False.elim ((bigger.trans_le (le_max_right 0 _)).ne fixed.symm)
  · exact zero
  · have lt : 0 < x.1 i := lt_of_le_of_ne (x.2.1 i) (fun h => not_lt_of_ge (lower x i h.symm) pos)
    have smaller : min 1 (x.1 i - g x i) < x.1 i :=
      (min_le_right ..).trans_lt (by linarith)
    exact False.elim ((max_lt lt smaller).ne fixed)

/-- Coordinatewise uniform error on the whole closed cube. -/
def Within (α : ℝ) (g f : Cube n → Fin m → ℝ) : Prop := ∀ x i, |g x i - f x i| ≤ α

/-- Closed-radius robustness demands an exact zero of every continuous perturbation. -/
def Robust (α : ℝ) (f : Cube n → Fin m → ℝ) : Prop :=
  ∀ g, Continuous g → Within α g f → ∃ x, g x = 0

theorem robust_of_faces (f : Cube n → Fin n → ℝ) (α : ℝ)
    (lower : ∀ x i, x.1 i = 0 → f x i ≤ -α)
    (upper : ∀ x i, x.1 i = 1 → α ≤ f x i) : Robust α f := by
  intro g hg near
  apply face_zero g hg
  · intro x i face
    have := (abs_le.mp (near x i)).2
    have := lower x i face
    linarith
  · intro x i face
    have := (abs_le.mp (near x i)).1
    have := upper x i face
    linarith

end PhysicalPnp.CubeFaceZero
