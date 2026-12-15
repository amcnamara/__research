import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TranslatingOneReturnedTagSector

/-- A sector used to compare two idle translates may differ from the
active sector whose receiver marginal equals that of the idle list. -/
theorem translatePair {G X : Type*} [AddGroup G] (D : X → X → Prop)
    (sym : ∀ x y, D x y → D y x) (T : G → X → X) (V : X → X)
    (b f g : G → X)
    (bt : ∀ u v, T u (b v) = b (u+v))
    (ft : ∀ u v, T u (f v) = f (u+v))
    (pull : ∀ u x y, D (T u x) (T u y) → D x y)
    (conv : ∀ u, V (b u) = g u)
    (vtest : ∀ x y, D (V x) (V y) → D x y)
    (fa : ∀ i j, i ≠ j → D (f i) (f j))
    (ga : ∀ i j, i ≠ j → D (g i) (g j))
    (hit : ∀ i, D (f i) (b 0)) :
    ∀ x y : G ⊕ G, x ≠ y → D (Sum.elim f b x) (Sum.elim f b y) := by
  have fb : ∀ i j, D (f i) (b j) := by
    intro i j
    apply pull (-j)
    rw [ft, bt, neg_add_cancel]
    apply hit
  intro x y ne
  cases x with
  | inl i =>
    cases y with
    | inl j => exact fa i j (fun h => ne (congrArg Sum.inl h))
    | inr j => exact fb i j
  | inr i =>
    cases y with
    | inl j => exact sym _ _ (fb j i)
    | inr j =>
      change D (b i) (b j)
      apply vtest
      rw [conv, conv]
      exact ga i j (fun h => ne (congrArg Sum.inr h))

theorem size {d : ℝ} (nonneg : 0 ≤ d) (guess : 1 ≤ d^2/(32+32)) :
    8 ≤ d := by
  by_contra! lt
  nlinarith

/-- Forward optimality leaves no room for a Holevo loss in the
retained helper system, even in a label refinement. -/
theorem noLoss {c gain loss residual : ℝ}
    (bound : c ≤ 7/4) (priority : 7/2 ≤ gain)
    (price : 2*c = gain + loss + residual)
    (mono : 0 ≤ loss) (weak : 0 ≤ residual) :
    loss = 0 ∧ c = 7/4 ∧ residual = 0 := by
  constructor
  · linarith
  constructor <;> linarith

theorem feedback {c χ : ℝ} (delivery : χ ≤ 2*c) (tag : 1 ≤ χ) :
    1/2 ≤ c := by linarith

#print axioms translatePair
#print axioms size
#print axioms noLoss
#print axioms feedback
end TranslatingOneReturnedTagSector
