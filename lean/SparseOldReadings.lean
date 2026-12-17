import OldAddressProjection

/-!
Projecting arbitrary sparse signed-cube proofs through a disjoint factor.

A and B index *formal coefficients*, not assignments. S.low and T.low
are the spans of the two projected menus. A step only requires that
its result have support in the menu; no downward closure or absence of
cancellations is assumed. The two linear operators can be singular.
-/

namespace SparseOldReadings
open OldAddressProjection

variable {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {S : Space K A} {T : Space K B}
  {f g : A → B → K}

/-- A row obtainable by a multiplication that fits the menu. -/
def Permitted (S : Space K A) (L : (A → K) →ₗ[K] (A → K)) : Prop :=
  ∀ v ∈ S.lines, L v ∈ S.low → L v ∈ S.lines

theorem act {L : (A → K) →ₗ[K] (A → K)} (ok : Permitted S L)
    (parent : Orthogonal S T f)
    (step : ∀ b, (fun a => g a b) = L (fun a => f a b))
    (room : ∀ b, (fun a => g a b) ∈ S.low) : Orthogonal S T g := by
  intro p q hp hq
  let v : A → K := fun a => ∑ b, q b * f a b
  have hv : v ∈ S.lines := detect (fun r hr => parent r q hr hq)
  have eg : (fun a => ∑ b, q b * g a b) = ∑ b, q b • (fun a => g a b) := by
    ext a
    simp [Finset.sum_apply]
  have eg' : (fun a => ∑ b, q b * g a b) = L v := by
    have ef : v = ∑ b, q b • (fun a => f a b) := by
      ext a
      simp [v, Finset.sum_apply]
    rw [ef, map_sum, eg]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, step]
  have low : L v ∈ S.low := by
    rw [← eg', eg]
    exact S.low.sum_mem fun b _ => S.low.smul_mem _ (room b)
  have er : (fun a => ∑ b, q b * g a b) ∈ S.lines := eg' ▸ ok v hv low
  exact hp _ er

theorem tensor {u : A → K} (hu : u ∈ S.lines) (w : B → K) :
    Orthogonal S T (fun a b => u a * w b) := by
  intro p q hp _
  have elem : (fun a => ∑ b, q b * (u a * w b)) ∈ S.lines := by
    have e : (fun a => ∑ b, q b * (u a * w b)) = (∑ b, q b * w b) • u := by
      ext a
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
    rw [e]
    exact S.lines.smul_mem _ hu
  exact hp _ elem

/-- A derivation on two disjoint sets of formal variables after a
    substitution. Linear closure and multiplication on either side are
    unrestricted apart from the projected output supports. -/
inductive Derived (S : Space K A) (T : Space K B) : (A → B → K) → Prop where
  | left {u} (w : B → K) : u ∈ S.lines → Derived S T (fun a b => u a * w b)
  | right {w} (u : A → K) : w ∈ T.lines → Derived S T (fun a b => w b * u a)
  | add {f g} : Derived S T f → Derived S T g → Derived S T (fun a b => f a b + g a b)
  | scale (c : K) {f} : Derived S T f → Derived S T (fun a b => c * f a b)
  | onLeft {f g L} : Derived S T f → Permitted S L →
      (∀ b, (fun a => g a b) = L (fun a => f a b)) →
      (∀ b, (fun a => g a b) ∈ S.low) → Derived S T g
  | onRight {f g L} : Derived S T f → Permitted T L →
      (∀ a, g a = L (f a)) → (∀ a, g a ∈ T.low) → Derived S T g

theorem keep (h : Derived S T f) : Orthogonal S T f := by
  induction h with
  | left w hu => exact tensor hu w
  | right u hw => exact (tensor hw u).swap
  | add _ _ ih jh => exact ih.add jh
  | scale c _ ih =>
    intro p q hp hq
    have e := congrArg (fun x => c * x) (ih p q hp hq)
    simpa only [mul_zero, Finset.mul_sum, mul_left_comm] using e
  | onLeft _ ok step room ih => exact act ok ih step room
  | @onRight f g _ _ ok step room ih =>
    exact (act (g := fun b a => g a b) ok ih.swap step room).swap

/-- Take 'unit' to be the coefficient vector of the empty cube.
    A joint proof of a pure conclusion has a projected proof on the
    remaining support if the deleted menu cannot refute. -/
theorem pureLine {unit : A → K} {v : B → K}
    (h : Derived S T (fun a b => v b * unit a)) (h1 : unit ∉ S.lines) :
    v ∈ T.lines := by
  apply detect
  intro q hq
  let c := ∑ b, q b * v b
  have hc : c • unit ∈ S.lines := by
    apply detect
    intro p hp
    simpa only [c, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc] using
      keep h p q hp hq
  by_contra hn
  have e := S.lines.smul_mem c⁻¹ hc
  rw [inv_smul_smul₀ (show c ≠ 0 from hn)] at e
  exact h1 e

#print axioms act
#print axioms keep
#print axioms pureLine
end SparseOldReadings
