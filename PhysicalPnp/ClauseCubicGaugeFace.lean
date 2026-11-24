import PhysicalPnp.CubicEncodingPhase
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

/-! Conditional second differences on Boolean coordinates and their behavior when a
public choice of coordinates is complemented. -/

namespace PhysicalPnp.ClauseCubicGauge

open CubicEncoding (sign)

abbrev Bits (n : ℕ) := Fin n → Bool

def switch (g x : Bits n) (i : Fin n) := g i ^^ x i

@[simp] theorem switch_twice (g x : Bits n) : switch g (switch g x)=x := by
  funext i
  cases h : g i <;> simp [switch,h]

def pin (x : Bits n) (i j : Fin n) (a b : Bool) : Bits n :=
  Function.update (Function.update x i a) j b

def curvature (E : Bits n → ℤ) (i j : Fin n) (x : Bits n) : ℤ :=
  E (pin x i j false false) + E (pin x i j true true) -
  E (pin x i j false true) - E (pin x i j true false)

def Submodular (E : Bits n → ℤ) : Prop :=
  ∀ i j, i≠j → ∀ x, curvature E i j x ≤ 0

theorem switch_pin (g x : Bits n) (i j : Fin n) (a b : Bool) :
    switch g (pin x i j a b) = pin (switch g x) i j (g i ^^ a) (g j ^^ b) := by
  funext k
  by_cases hj : k=j
  · subst k; simp [pin,switch]
  by_cases hi : k=i
  · subst k; simp [pin,switch,Function.update_of_ne hj]
  · simp [pin,switch,Function.update_of_ne hi,Function.update_of_ne hj]

theorem curvature_switch (E : Bits n → ℤ) (g : Bits n) (i j : Fin n) (x : Bits n) :
    curvature (fun y=>E (switch g y)) i j x =
      sign (g i)*sign (g j)*curvature E i j (switch g x) := by
  simp only [curvature,switch_pin]
  cases g i <;> cases g j <;> simp [sign] <;> ring

theorem curvature_scale (E : Bits n → ℤ) (c : ℤ) (i j : Fin n) (x : Bits n) :
    curvature (fun y=>c*E y) i j x = c*curvature E i j x := by unfold curvature; ring

theorem submodular_scale (E : Bits n → ℤ) {c : ℤ} (positive : 0<c) :
    Submodular (fun y=>c*E y) ↔ Submodular E := by
  simp only [Submodular,curvature_scale]
  exact ⟨fun h i j ne x=>nonpos_of_mul_nonpos_right (h i j ne x) positive,
    fun h i j ne x=>mul_nonpos_of_nonneg_of_nonpos positive.le (h i j ne x)⟩

end PhysicalPnp.ClauseCubicGauge
