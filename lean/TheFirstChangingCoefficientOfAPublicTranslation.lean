import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel

/- Translation testing uses the additive space of the supplied finite
field. In particular the scalar action here is by the prime subfield.
In the application f and g are formal polynomial vectors, T is a
translation, U allows only coefficient positions no larger than a
fixed key, and c reads one prime-field digit at that key. -/

namespace FirstTranslation

variable {p : ℕ} [Fact p.Prime] {A V : Type*}
variable [AddCommGroup A] [Module (ZMod p) A]
variable [AddCommGroup V] [Module (ZMod p) V]

theorem additiveSpan {P : A → Prop} (zero : P 0)
    (step : ∀ x y, P x → P y → P (x + y))
    {S : Set A} (initial : ∀ x ∈ S, P x)
    {x : A} (hx : x ∈ Submodule.span (ZMod p) S) : P x := by
  have rep (u : A) (hu : P u) (k : ℕ) : P (k • u) := by
    induction k with
    | zero => simpa using zero
    | succ k ih => rw [succ_nsmul]; exact step _ _ ih hu
  induction hx using Submodule.span_induction with
  | mem y hy => exact initial y hy
  | zero => exact zero
  | add x y _ _ h k => exact step x y h k
  | smul a y _ h =>
    have r := rep y h a.val
    rwa [← Nat.cast_smul_eq_nsmul (R := ZMod p), ZMod.natCast_zmod_val] at r

variable (T : A → V →ₗ[ZMod p] V)
variable (act : ∀ x y v, T (x + y) v = T x (T y v))
include act

/-- The affine cut interpolated from the anchor and generator shifts.
Every equality with the target g satisfies this equation, including
when the generating shifts are not linearly independent. -/
theorem coefficient (a : A) (f g : V) (S : Set A)
    (U : Submodule (ZMod p) V) (c : V →ₗ[ZMod p] ZMod p)
    (closed : ∀ x v, v ∈ U → T x v ∈ U)
    (fixed : ∀ x v, v ∈ U → c (T x v) = c v)
    (L : A →ₗ[ZMod p] ZMod p)
    (base : T a f - g ∈ U)
    (row : ∀ y ∈ S, T (a+y) f - g ∈ U ∧
                     c (T (a+y) f - g) = c (T a f - g) + L y)
    {x : A} (hx : x ∈ Submodule.span (ZMod p) S) :
    T (a+x) f - g ∈ U ∧ c (T (a+x) f - g) = c (T a f - g) + L x ∧
      (T (a+x) f = g → c (T a f - g) + L x = 0) := by
  let D (u : A) := T (a+u) f - g
  have cocycle (u v : A) : D (u+v) = D u + T u (D v - (T a f - g)) := by
    unfold D
    rw [map_sub, map_sub, map_sub, ← act, ← act, add_comm u a,
        ← add_assoc a, add_comm a u, add_assoc u]
    abel
  have all : D x ∈ U ∧ c (D x) = c (T a f - g) + L x := by
    refine additiveSpan (p := p)
      (P := fun w => D w ∈ U ∧ c (D w) = c (T a f - g) + L w)
      ?_ ?_ row hx
    · simpa [D] using base
    · intro u v hu hv
      have d := U.sub_mem hv.1 base
      rw [cocycle]
      refine ⟨U.add_mem hu.1 (closed u _ d), ?_⟩
      rw [map_add, fixed u _ d, map_sub c (D v) _, hu.2, hv.2, map_add]
      abel
  refine ⟨all.1, all.2, ?_⟩
  intro equal
  rw [← all.2]
  simp [D,equal]

/-- If every anchor and basis test is exact, the entire span works. -/
theorem done (a : A) (f g : V) {S : Set A}
    (base : T a f = g) (rows : ∀ y ∈ S, T (a+y) f = g)
    {x : A} (hx : x ∈ Submodule.span (ZMod p) S) :
    T (a+x) f = g := by
  have h := coefficient T act a f g S ⊥ 0 (by
    intro u v hv
    simp only [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]) (by simp) 0 (by simp [base])
    (fun y hy => by simp [rows y hy]) hx
  have result := h.1
  simpa [sub_eq_zero] using result

end FirstTranslation

#print axioms FirstTranslation.coefficient
#print axioms FirstTranslation.done
