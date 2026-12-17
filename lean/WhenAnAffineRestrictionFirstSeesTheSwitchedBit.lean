import Mathlib

namespace WhenAnAffineRestrictionFirstSeesTheSwitchedBit
open Finset

variable {I : Type} [DecidableEq I]

abbrev Answer (ι : Type) := (ι → Bool) → ZMod 2

/-- A sum of terms, each using at most d independent residual bits. -/
inductive Small {ι : Type} (d : ℕ) : Answer ι → Prop
  | term (s : Finset ι) (h : s.card ≤ d) (f : Answer ι)
      (reads : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) : Small d f
  | add {f g : Answer ι} (hf : Small d f) (hg : Small d g) : Small d (f + g)

omit [DecidableEq I] in
theorem Small.const (d : ℕ) (a : ZMod 2) : Small (ι := I) d (fun _ => a) :=
  .term ∅ (by simp) _ (by intros; rfl)

omit [DecidableEq I] in
theorem Small.mono {d t : ℕ} {f : Answer I} (h : Small d f) (le : d ≤ t) :
    Small t f := by
  induction h with
  | term s hs f hf => exact .term s (hs.trans le) f hf
  | add _ _ ha hb => exact .add ha hb

theorem Small.mul {d t : ℕ} {f g : Answer I} (hf : Small d f) (hg : Small t g) :
    Small (d+t) (f*g) := by
  induction hf with
  | add _ _ ha hb =>
    rw [add_mul]
    exact .add ha hb
  | term s hs f fs =>
    induction hg with
    | add _ _ ha hb =>
      rw [mul_add]
      exact .add ha hb
    | term u hu g gu =>
      apply Small.term (s ∪ u) ((card_union_le _ _).trans (Nat.add_le_add hs hu))
      intro x y h
      rw [Pi.mul_apply, Pi.mul_apply, fs x y (fun i hi => h i (mem_union_left _ hi)),
        gu x y (fun i hi => h i (mem_union_right _ hi))]

/-- Form all products of shifted factors. Each factor has degree at most L
    and its difference on the two words has degree zero. -/
theorem shiftProduct (L : ℕ) (rows : List (Answer I × Answer I))
    (localBound : ∀ p ∈ rows, Small L p.1 ∧ Small L p.2 ∧ Small 0 (p.1 - p.2)) :
    Small (L*rows.length) ((rows.map Prod.fst).prod) ∧
    Small (L*rows.length) ((rows.map Prod.snd).prod) ∧
    Small (L*(rows.length-1)) ((rows.map Prod.fst).prod - (rows.map Prod.snd).prod) := by
  induction rows with
  | nil =>
    simp only [List.map_nil, List.prod_nil, sub_self]
    exact ⟨Small.const _ 1, Small.const _ 1, Small.const _ 0⟩
  | cons p rows ih =>
    obtain ⟨h1,h2,h3⟩ := localBound p (by simp)
    obtain ⟨u,v,w⟩ := ih fun a ha => localBound a (List.mem_cons_of_mem _ ha)
    simp only [List.length_cons, List.map_cons, List.prod_cons, Nat.add_sub_cancel]
    refine ⟨(h1.mul u).mono (by rw [Nat.mul_succ, Nat.add_comm]),
            (h2.mul v).mono (by rw [Nat.mul_succ, Nat.add_comm]), ?_⟩
    cases rows with
    | nil => simpa using h3
    | cons a rest =>
      rw [show ∀ x y u v : Answer I, x*u-y*v=(x-y)*u+y*(u-v) by intros; ring]
      exact .add ((h3.mul u).mono (by simp))
        ((h2.mul w).mono (by simp only [List.length_cons, Nat.add_sub_cancel]
                             rw [Nat.mul_succ, Nat.add_comm]))

theorem Small.vanish [Fintype I] {d : ℕ} {f : Answer I} (h : Small d f)
    (lt : d < Fintype.card I) : ∑ x, f x = 0 := by
  induction h with
  | add _ _ ih ik => simp only [Pi.add_apply, sum_add_distrib, ih, ik, zero_add]
  | term s hs f hf =>
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra! ho
      have eq : s = univ := eq_univ_iff_forall.mpr ho
      rw [eq, card_univ] at hs
      omega
    let e : (I → Bool) ≃ (I → Bool) :=
      Function.Involutive.toPerm _
        (show Function.Involutive (fun x : I → Bool => Function.update x i (!x i)) by
          intro x
          simp)
    let a (x : I → Bool) := if x i then f x else 0
    have key (x : I → Bool) : f x = a x + a (e x) := by
      have hfix : f (Function.update x i (!x i)) = f x := by
        apply hf
        intro j hj
        exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
      change f x = a x + a (Function.update x i (!x i))
      unfold a
      rw [hfix, Function.update_self]
      cases x i <;> simp
    calc
      _ = ∑ x, (a x + a (e x)) := sum_congr rfl (fun x _ => key x)
      _ = 0 := by
        rw [sum_add_distrib, Equiv.sum_comp e a]
        exact (show ∀ b : ZMod 2, b + b = 0 by decide) _

theorem sameAnswers [Fintype I] {q L : ℕ} {keep : Answer I} (keepBound : Small q keep)
    (rows : List (Answer I × Answer I))
    (localBound : ∀ p ∈ rows, Small L p.1 ∧ Small L p.2 ∧ Small 0 (p.1 - p.2))
    (lt : q + L*(rows.length-1) < Fintype.card I) :
    (∑ x, keep x * (rows.map Prod.fst).prod x) =
    (∑ x, keep x * (rows.map Prod.snd).prod x) := by
  have h := (keepBound.mul (shiftProduct L rows localBound).2.2).vanish lt
  simp only [Pi.mul_apply, Pi.sub_apply, mul_sub, sum_sub_distrib, sub_eq_zero] at h
  exact h

#print axioms shiftProduct
#print axioms sameAnswers

end WhenAnAffineRestrictionFirstSeesTheSwitchedBit
