import PrismSyndromeAnchorFilter

/-!
Position counts in the field filter. A trial fixes some true field
anchors. A binary entry includes its own field position and functional.
Each bad field position needs many surviving wrong binary entries. The
argument allows arbitrarily many wrong full tables at that position.
-/
namespace PrismFieldAnchors
open PrismSyndromeAnchorFilter

variable {Z S B C : Type}

theorem charge (zs : List Z) (bins : Z → List B) (keep : B → Bool)
    (bad : Z → Bool) (price : Nat)
    (h : ∀ z ∈ zs, bad z = true → price ≤ ((bins z).filter keep).length) :
    price*(zs.filter bad).length ≤ ((zs.flatMap bins).filter keep).length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have k := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.filter_append, List.length_append]
    cases b : bad z with
    | false =>
      simp only [List.filter_cons, b, Bool.false_eq_true, if_false]
      omega
    | true =>
      have p := h z (by simp) b
      simp only [List.filter_cons, b, if_true, List.length_cons, Nat.mul_succ]
      omega

def trim (cs : List C) (zs : List Z) (active : C → Bool)
    (meet : C → Z → Bool) (need : Nat) :=
  cs.filter fun c => active c && decide (need ≤ (zs.filter (meet c)).length)

/-- In the favorable trial score by distinct field positions. -/
theorem recover (cs : List C) (zs : List Z) (trials : List S) (bins : Z → List B)
    (keep : S → B → Bool) (bad : S → Z → Bool)
    (active : S → C → Bool) (meet : S → C → Z → Bool) (truth : C → Bool)
    (need cap price misses : Nat)
    (few : ∀ b ∈ zs.flatMap bins, (trials.filter (fun s => keep s b)).length ≤ misses)
    (budget : (zs.flatMap bins).length*misses < trials.length*(price*(need-cap)))
    (multi : ∀ s z, z ∈ zs → bad s z = true → price ≤ ((bins z).filter (keep s)).length)
    (good : ∀ s c, truth c = true →
      active s c = true ∧ need ≤ (zs.filter (meet s c)).length)
    (roots : ∀ s c, truth c = false →
      ((zs.filter (fun z => !(bad s z))).filter (meet s c)).length ≤ cap) :
    ∃ s ∈ trials, trim cs zs (active s) (meet s) need = cs.filter truth := by
  have h : total trials (fun s => ((zs.flatMap bins).filter (keep s)).length) <
      trials.length*(price*(need-cap)) := by
    rw [swap]
    exact Nat.lt_of_le_of_lt (bound _ _ misses few) budget
  obtain ⟨s, hs, hsmall⟩ := findSparse _ _ _ h
  have p := charge zs bins (keep s) (bad s) price (multi s)
  have hsparse : (zs.filter (bad s)).length < need-cap := by
    apply Nat.lt_of_not_ge
    intro hg
    exact (Nat.not_le_of_lt hsmall) (Nat.le_trans (Nat.mul_le_mul_left price hg) p)
  refine ⟨s,hs,?_⟩
  unfold trim
  apply List.filter_congr
  intro c _
  cases ht : truth c with
  | true =>
    obtain ⟨a,b⟩ := good s c ht
    simp [a,b]
  | false =>
    have q := roots s c ht
    have step := (score zs (fun z => !(bad s z)) (meet s c)).2
    simp only [Bool.not_not, show (fun z => bad s z) = bad s by rfl] at step
    have no : ¬need ≤ (zs.filter (meet s c)).length := by omega
    simp [no]

#print axioms charge
#print axioms recover
end PrismFieldAnchors
