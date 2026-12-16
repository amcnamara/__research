import SharpSignedSections
import CorrectedCutsOnLightSections

/-! On each coset of one binary direction every named bit is the
restriction of some bounded-degree polynomial. Reproduce all lists of
at most t actual bits at the one YES on the same pool of genuine NOs. -/

open Finset Module LightSections
namespace PermissionSection
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {d t m : ℕ}

def ones (x : I → K) := univ.filter fun i => x i = 1

/-- The polynomial may depend on the whole answer and on the name.
A polynomial in coordinates on that affine space extends to one in
the raw bits, by extending each coordinate to an affine form. -/
def onAnswers (W : Space I) (d : ℕ) (f : (I → K) → K) : Prop :=
  ∀ x, ∃ P, Low d P ∧ ∀ u ∈ W, f (x + u) = P (ones (x + u))

theorem substitute {P : Finset I → K} (p : Low d P)
    (f : Finset (Fin m) → I → K) (lin : ∀ i, Low 1 (fun S => f S i)) :
    Low d (fun S => P (ones (f S))) := by
  induction p with
  | plus _ _ a b => exact .plus a b
  | term T w h =>
    have step := Low.table (fun i S => f S i) lin T.toList
      (fun a => if ∀ b ∈ a, b = 1 then w else 0)
    rw [length_toList, mul_one] at step
    convert step.raise h using 1
    funext S
    have eq : T ⊆ ones (f S) ↔ ∀ b ∈ T.toList.map (fun i => f S i), b = 1 := by
      simp [subset_iff, ones]
    exact if_congr eq rfl rfl

/-- The full subset denotes the origin. Each proper subset describes
a nonzero difference in the chosen basis. -/
def absent (S : Finset (Fin m)) (i : Fin m) : K := if i ∈ S then 0 else 1

theorem absent_zero (S : Finset (Fin m)) : absent S = 0 ↔ S = univ := by
  simp [funext_iff, absent, eq_univ_iff_forall]

omit [Fintype I] [DecidableEq I] in
theorem affine_coord (L : (Fin m → K) →ₗ[K] (I → K)) (x : I → K) (i : I) :
    Low 1 (fun S => (x + L (absent S)) i) := by
  let e (j : Fin m) (a : Fin m) : K := if a = j then 1 else 0
  have split (S : Finset (Fin m)) :
      absent S = ∑ j, (if j ∈ S then 0 else e j) := by
    funext a
    rw [sum_apply]
    have single (j : Fin m) :
        (if j ∈ S then (0 : Fin m → K) else e j) a =
        if a = j then absent S j else 0 := by
      by_cases h : j ∈ S <;> simp [e, absent, h]
    simp only [single, sum_ite_eq, mem_univ, if_true]
  let H (j : Fin m) (S : Finset (Fin m)) : K := if j ∈ S then 0 else L (e j) i
  have low (j : Fin m) : Low 1 (H j) := by
    convert Low.plus (Low.constant 1 (L (e j) i))
      (Low.term {j} (L (e j) i) (by simp)) using 1
    funext S
    have double : ∀ a : K, a + a = 0 := by decide
    by_cases h : j ∈ S <;> simp [H, h, double]
  convert Low.plus (Low.constant 1 (x i)) (Low.linear H low univ) using 1
  funext S
  rw [Pi.add_apply, split, map_sum, sum_apply]
  apply congrArg (x i + ·)
  apply sum_congr rfl
  intro j _
  by_cases h : j ∈ S <;> simp [H,h]

variable {N : Type}

theorem repeat_values {U W : Space I} (le : U ≤ W) (sz : dim U = t*d+1)
    (F : N → (I → K) → K) (low : ∀ j, onAnswers W d (F j))
    (x : I → K) (J : List N) (bound : J.length ≤ t) :
    ∃ u ∈ U, u ≠ 0 ∧ J.map (fun j => F j (x + u)) = J.map (fun j => F j x) := by
  let E := LinearEquiv.ofFinrankEq (R := K) (Fin (t*d+1) → K) U (by
    rw [finrank_pi, Fintype.card_fin]
    exact sz.symm)
  let L := U.subtype.comp E.toLinearMap
  let a (S : Finset (Fin (t*d+1))) := x + L (absent S)
  have each (j : N) : Low d (fun S => F j (a S)) := by
    obtain ⟨P,hp,e⟩ := low j x
    have eq : (fun S => F j (a S)) = fun S => P (ones (a S)) := by
      funext S
      exact e _ (le (E (absent S)).property)
    rw [eq]
    exact substitute hp a (affine_coord L x)
  let c := J.map (fun j => F j x)
  let test := fun l => if l = c then (1 : K) else 0
  have h := Low.table (fun j S => F j (a S)) each J test
  by_contra neg
  have miss (S : Finset (Fin (t*d+1))) (light : #S ≤ J.length * d) :
      test (J.map (fun j => F j (a S))) = 0 := by
    apply if_neg
    intro same
    apply neg
    refine ⟨L (absent S), (E (absent S)).property, ?_, same⟩
    intro zero
    have ep : E (absent S) = E 0 := by
      rw [map_zero]
      exact Subtype.ext zero
    have full := (absent_zero S).mp (E.injective ep)
    rw [full, card_univ, Fintype.card_fin] at light
    have := Nat.mul_le_mul_right d bound
    omega
  have bad := h.onBall miss univ
  have endpt : a univ = x := by simp [a, (absent_zero _).mpr rfl]
  simp [endpt, test, c] at bad

theorem shared_pool {A : Type} [Fintype A] [DecidableEq A]
    (hv : 136 ≤ Fintype.card A) (W : Space (Clause A)) (rank : 8 * (t * d) < dim W)
    (F : N → (Clause A → K) → K) (low : ∀ j, onAnswers W d (F j)) :
    ∃ x U, U ≤ W ∧ dim U = t*d+1 ∧ singleton x U ∧
      ∀ J : List N, J.length ≤ t →
        ∃ u ∈ U, u ≠ 0 ∧ ¬accepts (x + u) ∧
          J.map (fun j => F j (x + u)) = J.map (fun j => F j x) := by
  obtain ⟨V, l, size, x, yes⟩ := lower W hv
  obtain ⟨U, small, c⟩ := trim V (k := t*d+1) (by omega)
  refine ⟨x, U, small.trans l, c, fun u hu => yes u (small hu), ?_⟩
  intro J len
  obtain ⟨u,hu,ne,h⟩ := repeat_values (small.trans l) c F low x J len
  exact ⟨u, hu, ne, fun ok => ne ((yes u (small hu)).mp ok), h⟩

#print axioms shared_pool

end
end PermissionSection
