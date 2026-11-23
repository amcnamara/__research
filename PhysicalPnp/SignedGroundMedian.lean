import PhysicalPnp.SignedCut
import Mathlib.Data.Real.Basic

/-! Sorting three states at every spin can only reduce their total energy
when the three agree on a vertex cover of the repulsive bonds. The middle
state is the coordinatewise majority, even in a different local spin frame. -/

namespace PhysicalPnp.SignedGroundMedian

open SignedCut (Network)
open IsingSignedPatch (edgeCost)

def lower (a b c : Bool) := a && b && c
def middle (a b c : Bool) := (a && b) || (a && c) || (b && c)
def upper (a b c : Bool) := a || b || c

def combine (op : Bool → Bool → Bool → Bool) (x y z : V → Bool) (v : V) :=
  op (x v) (y v) (z v)

theorem middle_flip : ∀ (g a b c : Bool),
    middle (g ^^ a) (g ^^ b) (g ^^ c) = (g ^^ middle a b c) := by decide

private theorem bond_sort : ∀ (s a b c l m n : Bool),
    (s=true → (a=b ∧ b=c) ∨ (l=m ∧ m=n)) →
    edgeCost s (lower a b c) (lower l m n) + edgeCost s (middle a b c) (middle l m n) +
      edgeCost s (upper a b c) (upper l m n) ≤
      edgeCost s a l + edgeCost s b m + edgeCost s c n := by decide

private theorem site_sort (f : Bool → ℝ) (a b c : Bool) :
    f (lower a b c) + f (middle a b c) + f (upper a b c) = f a + f b + f c := by
  cases a <;> cases b <;> cases c <;> simp [lower,middle,upper] <;> ring

def energy [Fintype V] [Fintype E] (G : Network V E) (strength : E → ℝ)
    (field : V → Bool → ℝ) (x : V → Bool) : ℝ :=
  (∑ e, strength e * SignedCut.cost G x e) + ∑ v, field v (x v)

def Covers (G : Network V E) (pin : Fin k → V) :=
  ∀ e, G.negative e = true → ∃ i, pin i = G.left e ∨ pin i = G.right e

variable [Fintype V] [Fintype E] (G : Network V E) (strength : E → ℝ) (field : V → Bool → ℝ)

theorem sort_energy (pos : ∀ e, 0 ≤ strength e) (pin : Fin k → V) (cover : Covers G pin)
    (x y z : V → Bool) (agree : ∀ i, x (pin i) = y (pin i) ∧ y (pin i) = z (pin i)) :
    energy G strength field (combine lower x y z) + energy G strength field (combine middle x y z) +
      energy G strength field (combine upper x y z) ≤
      energy G strength field x + energy G strength field y + energy G strength field z := by
  have edges (e : E) := bond_sort (G.negative e) (x (G.left e)) (y (G.left e)) (z (G.left e))
    (x (G.right e)) (y (G.right e)) (z (G.right e)) (fun neg => by
      obtain ⟨i,h|h⟩ := cover e neg
      · exact Or.inl (h ▸ agree i)
      · exact Or.inr (h ▸ agree i))
  have bonds := Finset.sum_le_sum (s:=Finset.univ) (fun e _ =>
    mul_le_mul_of_nonneg_left (show ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ) from Nat.cast_le.mpr (edges e)) (pos e))
  have fields := Finset.sum_congr (rfl : (Finset.univ : Finset V)=Finset.univ)
    (fun v _ => site_sort (field v) (x v) (y v) (z v))
  simp only [Nat.cast_add,mul_add,Finset.sum_add_distrib] at bonds fields
  unfold energy SignedCut.cost combine
  linarith only [bonds,fields]

/-- Three near-ground states in the same pin sector give a majority state
whose excess is at most the sum of their three excesses. -/
theorem middle_energy (pos : ∀ e, 0 ≤ strength e) (pin : Fin k → V) (cover : Covers G pin)
    (x y z : V → Bool) (agree : ∀ i, x (pin i) = y (pin i) ∧ y (pin i) = z (pin i))
    (A : ℝ) (floor : ∀ s, A ≤ energy G strength field s) :
    energy G strength field (combine middle x y z) - A ≤
      (energy G strength field x-A) + (energy G strength field y-A) + (energy G strength field z-A) := by
  linarith only [sort_energy G strength field pos pin cover x y z agree,
    floor (combine lower x y z), floor (combine upper x y z)]

/-- Change the meaning of zero independently at every spin. -/
def switched (G : Network V E) (g : V → Bool) : Network V E :=
  { G with negative := fun e => G.negative e ^^ g (G.left e) ^^ g (G.right e) }

theorem switched_energy (g x : V → Bool) :
    energy (switched G g) strength (fun v b => field v (g v ^^ b)) (SignedCut.flip g x) =
      energy G strength field x := by
  have bond : ∀ s a b c d : Bool, edgeCost (s ^^ a ^^ b) (a ^^ c) (b ^^ d) = edgeCost s c d := by decide
  have cancel : ∀ a b : Bool, (a ^^ (a ^^ b)) = b := by decide
  simp only [energy, SignedCut.cost, SignedCut.flip, switched, bond, cancel]

end PhysicalPnp.SignedGroundMedian
