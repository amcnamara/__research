import Std

/- The stored rows retain their selector gate and their signed interior.
   The premises concern only one failed query, with arbitrary private pins. -/
namespace PrismHornSubsumption

variable {A B : Type}

abbrev Row (A B : Type) := List (A × Bool) × List (B × Bool)

def Hit (x : A → Bool) (g : List (A × Bool)) : Prop :=
  ∃ t ∈ g, x t.1 = t.2

def Rises (high now next : A → Bool) : Prop :=
  ∀ a, now a = high a → next a = high a

theorem reachesHigh {u v w : Bool} (h : u = v → w = v) (diff : u ≠ w) :
    v = w := by
  cases u <;> cases v <;> cases w <;> first | rfl | exact False.elim (diff rfl) | contradiction | exact False.elim (diff (h rfl).symm)

variable (rows kept : List (Row A B)) (high now next : A → Bool) (pins : (B → Bool) → Prop)
  (bad : ∀ y, pins y → ∃ r ∈ rows, ¬Hit now r.1 ∧ ¬Hit y r.2)
  (active : ∀ s ∈ kept, s ∈ rows ∧ ¬Hit now s.1)
  (cover : ∀ r ∈ rows, ¬Hit now r.1 → ∃ s ∈ kept, ∀ t ∈ s.2, t ∈ r.2)
  (up : Rises high now next)
  (sat : ∃ y, pins y ∧ ∀ r ∈ rows, Hit next r.1 ∨ Hit y r.2)

include bad active cover up sat in
theorem promotion :
    ∃ s ∈ kept, ∃ t ∈ s.1, now t.1 ≠ t.2 ∧ high t.1 = t.2 ∧ next t.1 = t.2 := by
  obtain ⟨y, hy, ok⟩ := sat
  obtain ⟨r, hr, off, fail⟩ := bad y hy
  obtain ⟨s, hs, sub⟩ := cover r hr off
  obtain ⟨orig, missed⟩ := active s hs
  rcases ok s orig with hit | interior
  · obtain ⟨t, ht, ht'⟩ := hit
    have diff : now t.1 ≠ t.2 := fun e => missed ⟨t, ht, e⟩
    exact ⟨s, hs, t, ht, diff,
      (reachesHigh (up t.1) (fun e => diff (e.trans ht'))).trans ht', ht'⟩
  · obtain ⟨t, ht, e⟩ := interior
    exact False.elim (fail ⟨t, sub t ht, e⟩)

include bad active cover up sat in
theorem uniqueHead (a : A) (head : ∀ s ∈ kept, ∀ t ∈ s.1, high t.1 = t.2 → t.1 = a) :
    now a ≠ high a ∧ next a = high a := by
  obtain ⟨s, hs, t, ht, hn, hh, hx⟩ := promotion rows kept high now next pins bad active cover up sat
  rw [← head s hs t ht hh]
  exact ⟨fun e => hn (e.trans hh), hx.trans hh.symm⟩

include bad active cover up sat in
theorem noHead (head : ∀ s ∈ kept, ∀ t ∈ s.1, high t.1 ≠ t.2) : False := by
  obtain ⟨s, hs, t, ht, _, hh, _⟩ := promotion rows kept high now next pins bad active cover up sat
  exact head s hs t ht hh

#print axioms promotion
#print axioms uniqueHead
#print axioms noHead

end PrismHornSubsumption
