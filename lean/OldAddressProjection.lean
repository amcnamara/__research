import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Eliminating an unrefuted component from filtered algebraic rules.

Use the two Boolean assignment spaces as A and B, with evaluations in K.
The spaces of available lines and parents with room for multiplication are
given separately. No normal form, semantic solution or expectation on the
unrefuted factor is required.
-/

namespace OldAddressProjection

variable {K A B : Type} [Field K]

structure Space (K A : Type) [Field K] where
  lines : Submodule K (A → K)
  low : Submodule K (A → K)

/-- For instance, every affine polynomial is admissible at a degree cap. -/
def Admits (S : Space K A) (x : A → K) : Prop :=
  ∀ f ∈ S.lines, f ∈ S.low → (fun a => x a * f a) ∈ S.lines

variable [Fintype A] [Fintype B]

def Kills (S : Space K A) (p : A → K) : Prop :=
  ∀ f ∈ S.lines, ∑ a, p a * f a = 0

theorem detect {S : Space K A} {f : A → K}
    (h : ∀ p, Kills S p → ∑ a, p a * f a = 0) : f ∈ S.lines := by
  classical
  by_contra hf
  obtain ⟨L, hn, hL⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hf inferInstance
  let p : A → K := fun a => L (Pi.single a 1)
  have dot (g : A → K) : ∑ a, p a * g a = L g := by
    have split : ∑ a, g a • (Pi.single a (1 : K) : A → K) = g := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [← split]
    simp [map_sum, p, mul_comm]
  apply hn
  rw [← dot]
  apply h
  intro g hg
  rw [dot]
  have hx : L g ∈ S.lines.map L := ⟨g, hg, rfl⟩
  rwa [hL, Submodule.mem_bot] at hx

def Orthogonal (S : Space K A) (T : Space K B) (f : A → B → K) : Prop :=
  ∀ p q, Kills S p → Kills T q → ∑ a, p a * (∑ b, q b * f a b) = 0

variable {S : Space K A} {T : Space K B} {f g : A → B → K}

theorem Orthogonal.swap (hf : Orthogonal S T f) :
    Orthogonal T S (fun b a => f a b) := by
  intro q p hq hp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simpa only [Finset.mul_sum, mul_left_comm] using hf p q hp hq

theorem Orthogonal.left {u : A → K} (h : u ∈ S.lines) :
    Orthogonal S T (fun a _ => u a) := by
  intro p q hp _
  simp only [← Finset.sum_mul]
  exact hp _ (S.lines.smul_mem (∑ b, q b) h)

theorem Orthogonal.add (hf : Orthogonal S T f) (hg : Orthogonal S T g) :
    Orthogonal S T (fun a b => f a b + g a b) := by
  intro p q hp hq
  simp only [mul_add, Finset.sum_add_distrib, hf p q hp hq, hg p q hp hq, add_zero]

theorem Orthogonal.timesLeft {x : A → K} (hf : Orthogonal S T f)
    (parent : ∀ b, (fun a => f a b) ∈ S.low) (hx : Admits S x) :
    Orthogonal S T (fun a b => x a * f a b) := by
  intro p q hp hq
  let v : A → K := fun a => ∑ b, q b * f a b
  have hv : v ∈ S.lines := detect (fun r hr => hf r q hr hq)
  have vl : v ∈ S.low := by
    have e : v = ∑ b, q b • (fun a => f a b) := by
      ext a
      simp [v, Finset.sum_apply]
    rw [e]
    exact S.low.sum_mem (fun b _ => S.low.smul_mem _ (parent b))
  have hprod := hp _ (hx v hv vl)
  simpa only [v, Finset.mul_sum, mul_left_comm] using hprod

/-- A wire may even multiply one admissible factor from each side. -/
inductive Wire (S : Space K A) (T : Space K B) : (A → B → K) → Prop where
  | product {x y} : Admits S x → Admits T y → Wire S T (fun a b => x a * y b)
  | add {u v} : Wire S T u → Wire S T v → Wire S T (fun a b => u a b + v a b)

theorem Orthogonal.wire {x : A → B → K} (hf : Orthogonal S T f)
    (hs : ∀ b, (fun a => f a b) ∈ S.low) (ht : ∀ a, f a ∈ T.low)
    (hx : Wire S T x) : Orthogonal S T (fun a b => x a b * f a b) := by
  induction hx with
  | @product u v hu hv =>
    have h := (hf.timesLeft hs hu).swap
    have ht' : ∀ a, (fun b => u a * f a b) ∈ T.low :=
      fun a => T.low.smul_mem (u a) (ht a)
    simpa only [mul_assoc, mul_left_comm] using (h.timesLeft ht' hv).swap
  | add _ _ ih jh =>
    simpa only [add_mul] using ih.add jh

theorem Orthogonal.remove (noRefutation : (1 : A → K) ∉ S.lines)
    {v : B → K} (h : Orthogonal S T (fun _ b => v b)) : v ∈ T.lines := by
  apply detect
  intro q hq
  have hw : (fun _ : A => ∑ b, q b * v b) ∈ S.lines :=
    detect (fun p hp => h p q hp hq)
  by_contra hn
  apply noRefutation
  have hr := S.lines.smul_mem (∑ b, q b * v b)⁻¹ hw
  have he : (∑ b, q b * v b)⁻¹ • (fun _ : A => ∑ b, q b * v b) = (1 : A → K) := by
    ext a
    exact inv_mul_cancel₀ hn
  rwa [he] at hr

variable {C : Type}

/-- An evaluation proof on the original, possibly signed, coordinates. -/
structure System (K C : Type) [Field K] where
  ax : (C → K) → Prop
  coord : (C → K) → Prop
  room : (C → K) → Prop

inductive Proof (U : System K C) : (C → K) → Prop where
  | given {u} : U.ax u → Proof U u
  | sum {u v} : Proof U u → Proof U v → Proof U (fun c => u c + v c)
  | scale {u} (r : K) : Proof U u → Proof U (fun c => r * u c)
  | step {x u} : U.coord x → Proof U u → U.room u → Proof U (fun c => x c * u c)

structure Restriction (U : System K C) (S : Space K A) (T : Space K B) where
  eval : A → B → C
  ax : ∀ u, U.ax u → Orthogonal S T (fun a b => u (eval a b))
  wire : ∀ x, U.coord x → Wire S T (fun a b => x (eval a b))
  room : ∀ u, U.room u →
    (∀ b, (fun a => u (eval a b)) ∈ S.low) ∧ (∀ a, (fun b => u (eval a b)) ∈ T.low)

theorem restrictProof {U : System K C} (R : Restriction U S T)
    {u} (hu : Proof U u) : Orthogonal S T (fun a b => u (R.eval a b)) := by
  induction hu with
  | given h => exact R.ax _ h
  | sum _ _ ih jh => exact ih.add jh
  | scale r _ ih =>
    intro p q hp hq
    have h := congrArg (fun x => r * x) (ih p q hp hq)
    simpa only [mul_zero, Finset.mul_sum, mul_left_comm] using h
  | step h _ low ih =>
    exact ih.wire (R.room _ low).1 (R.room _ low).2 (R.wire _ h)

/-- Projecting through the extra wires cannot prove any new statement
    on the retained variables. -/
theorem noNewLines {U : System K C} (R : Restriction U S T)
    (noRefutation : (1 : A → K) ∉ S.lines)
    {u : C → K} {v : B → K} (h : Proof U u) (e : ∀ a b, u (R.eval a b) = v b) :
    v ∈ T.lines := by
  apply Orthogonal.remove noRefutation
  simpa only [e] using restrictProof R h

#print axioms detect
#print axioms Orthogonal.wire
#print axioms noNewLines

end OldAddressProjection
