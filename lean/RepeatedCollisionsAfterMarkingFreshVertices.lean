import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Basic

/-! After sampling the ordinary switches, mark one set of vertices
in each bin. Different sets can meet only on the common core.
A bad colouring is injective on the core and fails on every set.
Padding nonempty rows by repeats is allowed. -/

namespace ColourPetals
open Function
open scoped Classical

variable {I V Q : Type*}

/-- Record a conflicting pair in every row and overwrite the first
endpoint by an extra digit. The second endpoint keeps its colour. -/
theorem restore (x y : I → V) (inj : Injective x)
    (apart : ∀ i j, x i ≠ y j) {c d : V → Q} {e f : I → Q}
    (hc : ∀ i, c (x i) = c (y i)) (hd : ∀ i, d (x i) = d (y i))
    (eq : extend x e c = extend x f d) : c = d ∧ e = f := by
  have rest : ∀ z, (¬∃ i, x i = z) → c z = d z := by
    intro z h
    simpa only [extend_apply' _ _ _ h] using congrFun eq z
  constructor
  · funext z
    by_cases hz : ∃ i, x i = z
    · obtain ⟨i,rfl⟩ := hz
      rw [hc,hd]
      exact rest _ (fun ⟨j,h⟩ => apart j i h)
    exact rest _ hz
  · funext i
    simpa only [inj.extend_apply] using congrFun eq (x i)

theorem count [Fintype I] [Fintype V] [Fintype Q] (s : Finset (V → Q))
    {a : ℕ} (row : I → Fin a → V) (core : Set V)
    (sep : ∀ i j, i ≠ j → ∀ u v, row i u = row j v → row i u ∈ core)
    (good : ∀ c ∈ s, Set.InjOn c core)
    (bad : ∀ c ∈ s, ∀ i, ∃ u v, row i u ≠ row i v ∧ c (row i u) = c (row i v)) :
    s.card * Fintype.card Q ^ Fintype.card I ≤
      (a * a) ^ Fintype.card I * Fintype.card Q ^ Fintype.card V := by
  have pairs : ∀ c : ↥s, ∀ i, ∃ p : Fin a × Fin a, row i p.1 ∉ core ∧
      row i p.1 ≠ row i p.2 ∧ c.val (row i p.1) = c.val (row i p.2) := by
    intro c i
    obtain ⟨u,v,ne,eq⟩ := bad _ c.property i
    by_cases h : row i u ∈ core
    · have hv : row i v ∉ core := fun h' => ne (good _ c.property h h' eq)
      exact ⟨(v,u),hv,Ne.symm ne,eq.symm⟩
    exact ⟨(u,v),h,ne,eq⟩
  choose p hp using pairs
  let X (w : I → Fin a × Fin a) := fun i => row i (w i).1
  let Y (w : I → Fin a × Fin a) := fun i => row i (w i).2
  let code (u : ↥s × (I → Q)) := (p u.1, extend (X (p u.1)) u.2 u.1.val)
  have inj : Injective code := by
    rintro ⟨c,e⟩ ⟨d,f⟩ eq
    have h : p c = p d := congrArg Prod.fst eq
    have ee : extend (X (p c)) e c.val = extend (X (p d)) f d.val :=
      congrArg Prod.snd eq
    rw [← h] at ee
    have ih : Injective (X (p c)) :=
      fun i j hij => by
        by_contra ne
        exact (hp c i).1 (sep i j ne _ _ hij)
    have ah : ∀ i j, X (p c) i ≠ Y (p c) j := by
      intro i j he
      by_cases ij : i = j
      · subst j
        exact (hp c i).2.1 he
      exact (hp c i).1 (sep i j ij _ _ he)
    have hd : ∀ i, d.val (X (p c) i) = d.val (Y (p c) i) := by
      rw [h]
      exact fun i => (hp d i).2.2
    obtain ⟨u,v⟩ := restore _ _ ih ah (fun i => (hp c i).2.2) hd ee
    exact Prod.ext (Subtype.ext u) v
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin]
    using Fintype.card_le_of_injective code inj

end ColourPetals

#print axioms ColourPetals.count
