import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! An integer cubical boundary certificate for three sign coordinates. A cube
is triangulated by its six increasing paths between opposite corners. The
finite identities work for arbitrary integer labels, including sign bits
obtained by sampling a perturbed field. -/
namespace PhysicalPnp.RobustBoundary
open scoped BigOperators

abbrev Label := Fin 3 → ℤ
abbrev Grid := ℕ → ℕ → ℕ → Label
abbrev Corners := Bool → Bool → Bool → Label

def line (a b : Label) : ℤ := a 1 * (b 2-a 2)

def tri (a b c : Label) : ℤ := a 0 * (b 1-a 1) * (c 2-b 2)

def tet (a b c d : Label) : ℤ := (b 0-a 0) * (c 1-b 1) * (d 2-c 2)

theorem tet_boundary (a b c d : Label) :
    tet a b c d = tri b c d - tri a c d + tri a b d - tri a b c := by
  unfold tet tri
  ring

theorem tri_boundary (a b c : Label) :
    tri a b c = a 0 * (line b c - line a c + line a b) := by
  unfold tri line
  ring

def face (a b c d : Label) : ℤ := tri a b d - tri a c d

def cube (l : Corners) : ℤ :=
  let a := l false false false
  let b := l true false false
  let c := l false true false
  let d := l false false true
  let e := l true true false
  let f := l true false true
  let g := l false true true
  let h := l true true true
  tet a b e h - tet a b f h - tet a c e h + tet a c g h + tet a d f h - tet a d g h

theorem cube_boundary (l : Corners) :
    cube l =
      (face (l true false false) (l true true false) (l true false true) (l true true true) -
       face (l false false false) (l false true false) (l false false true) (l false true true)) -
      (face (l false true false) (l true true false) (l false true true) (l true true true) -
       face (l false false false) (l true false false) (l false false true) (l true false true)) +
      (face (l false false true) (l true false true) (l false true true) (l true true true) -
       face (l false false false) (l true false false) (l false true false) (l true true false)) := by
  simp only [cube, tet_boundary, face]
  ring

theorem cube_zero_of_constant (l : Corners) (i : Fin 3) (v : ℤ)
    (constant : ∀ a b c, l a b c i = v) : cube l = 0 := by
  fin_cases i
  · change ∀ a b c, l a b c 0 = v at constant
    simp [cube, tet, constant]
  · change ∀ a b c, l a b c 1 = v at constant
    simp [cube, tet, constant]
  · change ∀ a b c, l a b c 2 = v at constant
    simp [cube, tet, constant]

def block (p : Grid) (i j k : ℕ) : Corners :=
  fun a b c => p (i+a.toNat) (j+b.toNat) (k+c.toNat)

def faceX (p : Grid) (i j k : ℕ) :=
  face (p i j k) (p i (j+1) k) (p i j (k+1)) (p i (j+1) (k+1))

def faceY (p : Grid) (i j k : ℕ) :=
  face (p i j k) (p (i+1) j k) (p i j (k+1)) (p (i+1) j (k+1))

def faceZ (p : Grid) (i j k : ℕ) :=
  face (p i j k) (p (i+1) j k) (p i (j+1) k) (p (i+1) (j+1) k)

def box (p : Grid) (nx ny nz : ℕ) : ℤ :=
  ∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range ny, ∑ k ∈ Finset.range nz, cube (block p i j k)

theorem delta_sum (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i+1)-f i) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem box_boundary (p : Grid) (nx ny nz : ℕ) :
    box p nx ny nz =
      (∑ j ∈ Finset.range ny, ∑ k ∈ Finset.range nz, (faceX p nx j k-faceX p 0 j k)) -
      (∑ i ∈ Finset.range nx, ∑ k ∈ Finset.range nz, (faceY p i ny k-faceY p i 0 k)) +
      (∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range ny, (faceZ p i j nz-faceZ p i j 0)) := by
  have cell (i j k : ℕ) : cube (block p i j k) =
      (faceX p (i+1) j k-faceX p i j k) - (faceY p i (j+1) k-faceY p i j k) +
      (faceZ p i j (k+1)-faceZ p i j k) := by
    simpa [block,faceX,faceY,faceZ] using cube_boundary (block p i j k)
  have tx :
      (∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range ny, ∑ k ∈ Finset.range nz,
        (faceX p (i+1) j k-faceX p i j k)) =
      ∑ j ∈ Finset.range ny, ∑ k ∈ Finset.range nz, (faceX p nx j k-faceX p 0 j k) := by
    simpa only [Finset.sum_sub_distrib] using
      delta_sum (fun i => ∑ j ∈ Finset.range ny, ∑ k ∈ Finset.range nz, faceX p i j k) nx
  have ty (i : ℕ) :
      (∑ j ∈ Finset.range ny, ∑ k ∈ Finset.range nz, (faceY p i (j+1) k-faceY p i j k)) =
      ∑ k ∈ Finset.range nz, (faceY p i ny k-faceY p i 0 k) := by
    simpa only [Finset.sum_sub_distrib] using
      delta_sum (fun j => ∑ k ∈ Finset.range nz, faceY p i j k) ny
  have ty' := Finset.sum_congr (rfl : Finset.range nx=_) (fun i _ => ty i)
  have tz (i : ℕ) := Finset.sum_congr (rfl : Finset.range ny=_)
    (fun j _ => delta_sum (faceZ p i j) nz)
  have tz' := Finset.sum_congr (rfl : Finset.range nx=_) (fun i _ => tz i)
  unfold box
  simp only [cell, Finset.sum_add_distrib, Finset.sum_sub_distrib] at tx ty' tz' ⊢
  exact congrArg₂ (·+·) (congrArg₂ (·-·) tx ty') tz'

end PhysicalPnp.RobustBoundary
