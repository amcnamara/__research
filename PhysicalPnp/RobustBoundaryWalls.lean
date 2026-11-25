import PhysicalPnp.RobustBoundaryStokes
import Mathlib.Tactic

/-! Computing the exterior charge of square-fan prisms. Each boundary segment
lies on a specified side of a square; all signs away from that side and its
endpoints may fluctuate, including between adjacent sampling vertices. -/
namespace PhysicalPnp.RobustBoundary
open scoped BigOperators

abbrev Wall := ℕ → ℕ → Label

def plane (p : Wall) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    face (p i j) (p (i+1) j) (p i (j+1)) (p (i+1) (j+1))

def side (p : Grid) (i n : ℕ) := plane (p i) n

theorem face_boundary (a b c d : Label) :
    face a b c d = a 0 * ((line b d - line a c) - (line c d - line a b)) := by
  simp only [face,tri_boundary]
  ring

theorem plane_second_constant (p : Wall) (n : ℕ) (v : ℤ) (fixed : ∀ i j, p i j 1 = v) :
    plane p n = 0 := by simp [plane,face,tri,fixed]

theorem plane_vertical (p : Wall) (n : ℕ) (u l r : ℤ)
    (fixed : ∀ i j, p i j 0 = u) (left : ∀ j, p 0 j 1 = l)
    (right : ∀ j, p n j 1 = r) (bottom : ∀ i, p i 0 2 = 0) (top : ∀ i, p i n 2 = 1) :
    plane p n = u*(r-l) := by
  let v (i j : ℕ) := line (p i j) (p i (j+1))
  let h (i j : ℕ) := line (p i j) (p (i+1) j)
  have cell (i j : ℕ) :
      face (p i j) (p (i+1) j) (p i (j+1)) (p (i+1) (j+1)) =
        u*((v (i+1) j-v i j)-(h i (j+1)-h i j)) := by rw [face_boundary, fixed]
  have hv :
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (v (i+1) j-v i j)) =
      ∑ j ∈ Finset.range n, (v n j-v 0 j) := by
    simpa only [Finset.sum_sub_distrib] using delta_sum (fun i => ∑ j ∈ Finset.range n, v i j) n
  have hh (i : ℕ) : (∑ j ∈ Finset.range n, (h i (j+1)-h i j)) = 0 := by
    rw [delta_sum]; simp [h,line,top,bottom]
  have hc (i : ℕ) (w : ℤ) (fixed' : ∀ j, p i j 1=w) :
      (∑ j ∈ Finset.range n, v i j) = w := by
    simp only [v,line,fixed',← Finset.mul_sum]
    rw [delta_sum (fun j => p i j 2),top,bottom,sub_zero,mul_one]
  unfold plane
  simp only [cell,← Finset.mul_sum]
  congr 1
  calc
    _ = (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (v (i+1) j-v i j)) -
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (h i (j+1)-h i j)) := by
          simp only [Finset.sum_sub_distrib]
    _ = r-l := by rw [hv,Finset.sum_sub_distrib,hc n r right,hc 0 l left]; simp [hh]

/-- At the collapsed axis the angular coordinate is immaterial. The two ends
in the height coordinate have fixed signs. Seam terms are kept explicitly
until neighboring prism charts are glued. -/
theorem prism (p : Grid) (n : ℕ) (axis : ∀ i k, p i 0 k = p 0 0 k)
    (bottom : ∀ i j, p i j 0 2 = 0) (top : ∀ i j, p i j n 2 = 1) :
    box p n n n = side p n n - side p 0 n - plane (fun i k => p i n k) n := by
  have ya (i k : ℕ) : faceY p i 0 k = 0 := by simp [faceY,face,tri,axis]
  have z₀ (i j : ℕ) : faceZ p i j 0=0 := by simp [faceZ,face,tri,bottom]
  have z₁ (i j : ℕ) : faceZ p i j n=0 := by simp [faceZ,face,tri,top]
  rw [box_boundary]
  simp only [ya, z₀, z₁, sub_zero, Finset.sum_const_zero, add_zero]
  simp only [side,plane,faceX,faceY,Finset.sum_sub_distrib]

/-- Side specifications use the two sign bits at the endpoints of a vertical
square edge. A horizontal edge needs just its constant second sign. -/
inductive Edge
  | horizontal (v : Bool)
  | vertical (u left right : Bool)
  deriving DecidableEq, Repr

def digit (b : Bool) : ℤ := if b then 1 else 0

def Edge.charge : Edge → ℤ
  | .horizontal _ => 0
  | .vertical u l r => digit u*(digit r-digit l)

def Edge.Guard (e : Edge) (p : Wall) (n : ℕ) : Prop :=
  match e with
  | .horizontal v => ∀ i j, p i j 1 = digit v
  | .vertical u l r =>
    (∀ i j, p i j 0 = digit u) ∧ (∀ j, p 0 j 1 = digit l) ∧ (∀ j, p n j 1 = digit r)

theorem guarded_charge (e : Edge) (p : Wall) (n : ℕ)
    (spec : e.Guard p n) (bottom : ∀ i, p i 0 2 = 0) (top : ∀ i, p i n 2 = 1) :
    plane p n = e.charge := by
  cases e with
  | horizontal v => exact plane_second_constant p n _ spec
  | vertical u l r => exact plane_vertical p n _ _ _ spec.1 spec.2.1 spec.2.2 bottom top

end PhysicalPnp.RobustBoundary
