import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel

/-!
At a proposed address, Q i averages out the i-th component but
keeps the same boundary signs. S i averages it and changes the address.
The surviving kernels carry two different sets of relations.
-/
namespace SwitchingAComponentInsideTheMomentTest

variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]

structure Split (I k V : Type) [Field k] [AddCommGroup V] [Module k V] where
  Q : I → V →ₗ[k] V
  S : I → V →ₗ[k] V
  qq : ∀ i x, Q i (Q i x) = Q i x
  qs : ∀ i x, Q i (S i x) = S i x
  sq : ∀ i x, S i (Q i x) = S i x
  ss : ∀ i x, S i (S i x) = Q i x
  cq : ∀ i j x, Q i (Q j x) = Q j (Q i x)
  cs : ∀ i j x, Q i (S j x) = S j (Q i x)

variable (a : Split I k V)

def rest : List I → V →ₗ[k] V
  | [] => LinearMap.id
  | i::l => (rest l).comp (LinearMap.id - a.Q i)

def flip : List I → V →ₗ[k] V
  | [] => 0
  | i::l => a.S i + (flip l).comp (LinearMap.id - a.Q i)

theorem rest_zero (l : List I) (x : V)
    (h : ∃ i ∈ l, a.Q i x = x) : rest a l x = 0 := by
  induction l generalizing x with
  | nil => simp at h
  | cons j l ih =>
    obtain ⟨i, hi, e⟩ := h
    simp only [rest, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [e, sub_self, map_zero]
    · apply ih
      exact ⟨i,hi, by rw [map_sub, a.cq i, e]⟩

theorem commute (l : List I) (i : I) (x : V) :
    a.Q i (flip a l x) = flip a l (a.Q i x) := by
  induction l generalizing x with
  | nil => simp [flip]
  | cons j l ih =>
    simp only [flip, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_add, ih, a.cs i, map_sub, a.cq i]

theorem twice (l : List I) (x : V) :
    flip a l (flip a l x) = x - rest a l x := by
  induction l generalizing x with
  | nil => simp [flip, rest]
  | cons i l ih =>
    simp only [flip,rest, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    have e : a.Q i (flip a l (x - a.Q i x)) = 0 := by
      rw [commute, map_sub, a.qq, sub_self, map_zero]
    have f : a.S i (flip a l (x - a.Q i x)) = 0 := by
      rw [← a.sq i (flip a l _), e, map_zero]
    rw [map_add, a.ss, f, map_add (a.Q i), a.qs, e, add_zero, add_zero,
      add_sub_cancel_left, ih]
    abel

theorem closed (l : List I) {U W : Submodule k V}
    (hold : ∀ i x, x ∈ U → a.Q i x ∈ U)
    (send : ∀ i x, x ∈ U → a.S i x ∈ W)
    (x : V) (e : x ∈ U) : flip a l x ∈ W := by
  induction l generalizing x with
  | nil => simp [flip]
  | cons i l ih =>
    exact W.add_mem (send i x e) (ih (x - a.Q i x) (U.sub_mem e (hold i x e)))

theorem involution {M : Set V} (span : Submodule.span k M = ⊤)
    (l : List I) (miss : ∀ x ∈ M, ∃ i ∈ l, a.Q i x = x) (v : V) :
    flip a l (flip a l v) = v := by
  have h : Submodule.span k M ≤ LinearMap.ker (rest a l) :=
    Submodule.span_le.mpr (fun x hx => LinearMap.mem_ker.mpr (rest_zero a l x (miss x hx)))
  have e : rest a l v = 0 := LinearMap.mem_ker.mp (h (by rw [span]; trivial))
  rw [twice,e,sub_zero]

/-- Nullities agree without choosing optimizers or an ordering of eigenvectors. -/
theorem same (U W : Submodule k V)
    (holdU : ∀ i x, x ∈ U → a.Q i x ∈ U)
    (holdW : ∀ i x, x ∈ W → a.Q i x ∈ W)
    (sendU : ∀ i x, x ∈ U → a.S i x ∈ W)
    (sendW : ∀ i x, x ∈ W → a.S i x ∈ U)
    {M : Set V} (span : Submodule.span k M = ⊤)
    (l : List I) (miss : ∀ x ∈ M, ∃ i ∈ l, a.Q i x = x) :
    Module.finrank k U = Module.finrank k W := by
  let b : U ≃ₗ[k] W := {
    toFun := fun x => ⟨flip a l x.val, closed a l holdU sendU _ x.property⟩
    map_add' := fun x y => Subtype.ext (map_add (flip a l) x.val y.val)
    map_smul' := fun c x => Subtype.ext (map_smul (flip a l) c x.val)
    invFun := fun x => ⟨flip a l x.val, closed a l holdW sendW _ x.property⟩
    left_inv := fun x => Subtype.ext (involution a span l miss x.val)
    right_inv := fun x => Subtype.ext (involution a span l miss x.val)
  }
  exact b.finrank_eq

#print axioms rest_zero
#print axioms twice
#print axioms same
end SwitchingAComponentInsideTheMomentTest
