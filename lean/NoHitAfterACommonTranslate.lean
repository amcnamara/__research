import Mathlib

namespace NoHitAfterACommonTranslate

abbrev Event := List Bool → ℝ

noncomputable def mean : ℕ → Event → ℝ
  | 0, f => f []
  | n+1, f => (mean n (fun x => f (false :: x)) + mean n (fun x => f (true :: x))) / 2

/-- Monotone decreasing on the relevant cube only. -/
def down : ℕ → Event → Prop
  | 0, _ => True
  | n+1, f => down n (fun x => f (false :: x)) ∧ down n (fun x => f (true :: x)) ∧
      ∀ x : List Bool, x.length = n → f (true :: x) ≤ f (false :: x)

lemma compare (n : ℕ) (f g : Event)
    (h : ∀ x : List Bool, x.length = n → f x ≤ g x) : mean n f ≤ mean n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [mean, mean]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply add_le_add
    · apply ih
      exact fun x hx => h (false :: x) (by simp [hx])
    · apply ih
      exact fun x hx => h (true :: x) (by simp [hx])

theorem association (n : ℕ) (f g : Event) (hf : down n f) (hg : down n g) :
    mean n f * mean n g ≤ mean n (fun x => f x * g x) := by
  induction n generalizing f g with
  | zero => exact le_rfl
  | succ n ih =>
    rw [down] at hf hg
    have l := ih _ _ hf.1 hg.1
    have r := ih _ _ hf.2.1 hg.2.1
    have a := compare n (fun x => f (true :: x)) (fun x => f (false :: x)) hf.2.2
    have b := compare n (fun x => g (true :: x)) (fun x => g (false :: x)) hg.2.2
    have c := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
    simp only [mean]
    linarith only [l, r, c]

lemma productDown (n : ℕ) (f g : Event) (hf : down n f) (hg : down n g)
    (af : ∀ x, 0 ≤ f x) (ag : ∀ x, 0 ≤ g x) : down n (fun x => f x * g x) := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    rw [down] at hf hg ⊢
    refine ⟨ih _ _ hf.1 hg.1 (fun x => af _) (fun x => ag _),
      ih _ _ hf.2.1 hg.2.1 (fun x => af _) (fun x => ag _), ?_⟩
    intro x hx
    exact mul_le_mul (hf.2.2 x hx) (hg.2.2 x hx) (ag _) (af _)

noncomputable def joint : List Event → Event
  | [] => fun _ => 1
  | f :: fs => fun x => f x * joint fs x

theorem miss (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (fs : List Event)
    (h : ∀ f ∈ fs, down n f ∧ (∀ x, 0 ≤ f x) ∧ a ≤ mean n f) :
    down n (joint fs) ∧ (∀ x, 0 ≤ joint fs x) ∧ a ^ fs.length ≤ mean n (joint fs) := by
  induction fs with
  | nil =>
    have c : mean n (fun _ => 1) = 1 := by
      clear h
      induction n with
      | zero => rfl
      | succ n ih => simp [mean, ih]
    have d : down n (fun _ => 1) := by
      clear h c
      induction n with
      | zero => trivial
      | succ n ih => simp [down, ih]
    simp [joint, c, d]
  | cons f fs ih =>
    obtain ⟨df, nf, mf⟩ := h f (by simp)
    obtain ⟨ds, ns, ms⟩ := ih (fun g hg => h g (by simp [hg]))
    rw [joint, List.length_cons, pow_succ']
    refine ⟨productDown n f _ df ds nf ns, fun x => mul_nonneg (nf x) (ns x), ?_⟩
    exact (mul_le_mul mf ms (pow_nonneg ha _) (ha.trans mf)).trans (association n f _ df ds)

#print axioms association
#print axioms miss

end NoHitAfterACommonTranslate
