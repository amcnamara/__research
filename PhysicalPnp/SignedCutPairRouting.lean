import PhysicalPnp.SignedCutQuotient
import Mathlib.Algebra.Module.LinearMap.Basic

/-! A signed score is linear in the reported pair table. Singleton and
two-site Boolean cuts span all symmetric tables with zero diagonal. This
transfers the cut-routing identity to arbitrary such readings. -/
namespace PhysicalPnp.SignedCutPairRouting

open SignedCut (Network polarity weight)
open IsingListPatch (Source order lift)

abbrev Table (I : Type*) := I → I → ℝ

noncomputable def score [Fintype E] (G : Network V E) (x : V → Bool) (D : Table V) :=
  ∑ e, (polarity G x e : ℝ)*D (G.left e) (G.right e)

noncomputable def evaluate [Fintype E] (G : Network V E) (x : V → Bool) (ρ : V → I) :
    Table I →ₗ[ℝ] ℝ where
  toFun D := score G x (fun a b => D (ρ a) (ρ b))
  map_add' D H := by simp [score, mul_add, Finset.sum_add_distrib]
  map_smul' c D := by
    simp only [score, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring

def cut (u : I → Bool) (a b : I) : ℝ := if u a ^^ u b then 1 else 0

theorem evaluate_cut [Fintype E] (G : Network V E) (x : V → Bool) (ρ : V → I) (u : I → Bool) :
    evaluate G x ρ (cut u) = (weight G x (u ∘ ρ) : ℝ) := by
  unfold weight
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases h : u (ρ (G.left e)) ^^ u (ρ (G.right e)) <;> simp [cut, SignedCut.crosses, h]

section Span
variable {I : Type*} [LinearOrder I]

private def single (i : I) (a : I) := decide (i=a)
private def both (i j : I) (a : I) := decide (i=a ∨ j=a)
private def directed (i j a b : I) : ℝ := if i=a then if j=b then 1 else 0 else 0
private noncomputable def atom (i j : I) (a b : I) := directed i j a b + directed i j b a

/-- Twice one undirected pair indicator is a signed combination of three cuts. -/
private theorem double_atom (i j : I) (ne : i ≠ j) :
    (2 : ℝ) • atom i j = cut (single i) + cut (single j) - cut (both i j) := by
  funext a b
  by_cases ia : i=a <;> by_cases ja : j=a <;> by_cases ib : i=b <;> by_cases jb : j=b <;>
    simp_all [atom, directed, single, both, cut] <;> norm_num

private theorem select [Fintype I] (c : Table I) (a b : I) :
    (∑ i, ∑ j, c i j * directed i j a b) = c a b := by
  simp [directed, mul_ite]

private theorem expansion [Fintype I] (D : Table I) (sym : ∀ i j, D i j = D j i)
    (diag : ∀ i, D i i = 0) :
    D = ∑ i, ∑ j, (if i<j then D i j else 0) • atom i j := by
  let c : Table I := fun i j => if i<j then D i j else 0
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change D a b = ∑ i, ∑ j, c i j * (directed i j a b + directed i j b a)
  simp only [mul_add, Finset.sum_add_distrib, select]
  rcases lt_trichotomy a b with lt|eq|gt
  · simp [c, lt, lt.asymm]
  · subst b; simp [c, diag]
  · simp [c, gt, gt.asymm, sym a b]

/-- Two linear scoring rules agreeing on all Boolean cuts agree on the
entire symmetric zero-diagonal table space, including signed combinations. -/
theorem determined_by_cuts [Fintype I] (L : Table I →ₗ[ℝ] ℝ) (onCut : ∀ u, L (cut u)=0)
    (D : Table I) (sym : ∀ i j, D i j = D j i) (diag : ∀ i, D i i = 0) : L D = 0 := by
  have zero (i j : I) (lt : i<j) : L (atom i j) = 0 := by
    have double := congrArg L (double_atom i j lt.ne)
    simp only [map_smul, map_sub, map_add, onCut, smul_eq_mul] at double
    linarith
  rw [expansion D sym diag, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  by_cases lt : i<j <;> simp [lt, zero]

end Span

/-- The private patches associated with a source bond copy its left input
vertex. The geometric cables copy the label of their starting patch. -/
def patchLabel (F : Source n m) (v : Fin (order n m)) : Fin n :=
  if old : v.val<n then ⟨v.val, old⟩ else if lower : v.val<n+m then F.left ⟨v.val-n, by omega⟩
    else F.left ⟨v.val-(n+m), by have := v.isLt; unfold order at this; omega⟩

abbrev Site (n m : ℕ) := IsingPatchLayout.Spin (order n m)
def label (F : Source n m) (p : Site n m) : Fin n := patchLabel F (IsingSpatialWitness.label p)

theorem copy (F : Source n m) (u : Fin n → Bool) : lift F u = u ∘ label F := by
  funext p
  unfold lift IsingSignedPatch.lift Function.comp label patchLabel IsingListPatch.extend
  split_ifs <;> rfl

theorem twice (F : Source n m) (x : Fin n → Bool) (D : Table (Fin n))
    (sym : ∀ i j, D i j = D j i) (diag : ∀ i, D i i = 0) :
    score (SignedCutQuotient.graph F) (lift F x) (fun a b => D (label F a) (label F b)) =
      2 * score (SignedCut.ofListSource F) x D := by
  let L := evaluate (SignedCutQuotient.graph F) (lift F x) (label F)
    - (2 : ℝ) • evaluate (SignedCut.ofListSource F) x id
  have mask (u) : L (cut u) = 0 := by
    change evaluate _ _ _ (cut u) - 2*evaluate (SignedCut.ofListSource F) x id (cut u) = 0
    rw [evaluate_cut, evaluate_cut, ← copy]
    have h := SignedCutQuotient.lift_weight F x u
    change weight (SignedCutQuotient.graph F) (lift F x) (lift F u) = 2*weight (SignedCut.ofListSource F) x u at h
    rw [h]
    push_cast
    simp
  exact sub_eq_zero.mp (determined_by_cuts L mask D sym diag)

end PhysicalPnp.SignedCutPairRouting
