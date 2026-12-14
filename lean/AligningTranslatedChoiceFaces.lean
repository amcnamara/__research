/- Equal differences of distinct labels determine the unordered edge. -/
namespace AligningTranslatedChoiceFaces

theorem noPeriod {ι V : Type} [DecidableEq ι] (sum : ι → ι → V) (zero : V)
    (diag : ∀ i, sum i i = zero)
    (edge : ∀ i j k l, i ≠ j → sum i j = sum k l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k))
    {a b c : ι} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u v w : ι) (sameB : sum a u = sum b v) (sameC : sum a u = sum c w) :
    sum a u = zero := by
  cases decEq a u with
  | isTrue eq => exact eq ▸ diag a
  | isFalse ne =>
    rcases edge _ _ _ _ ne sameB with p | p
    · exact (ab p.1).elim
    rcases edge _ _ _ _ ne sameC with q | q
    · exact (ac q.1).elim
    exact (bc (p.2.symm.trans q.2)).elim

variable {A B : Type}

def odd (p : B → Bool) : List B → Bool
  | [] => false
  | b :: t => if p b then !(odd p t) else odd p t

theorem occurs (p : B → Bool) (slots : List B) (h : odd p slots = true) :
    ∃ b, b ∈ slots ∧ p b = true := by
  induction slots with
  | nil => contradiction
  | cons b t ih =>
    cases e : p b with
    | true => exact ⟨b, List.Mem.head _, e⟩
    | false =>
      rw [odd, e] at h
      obtain ⟨c, hc, ok⟩ := ih h
      exact ⟨c, List.Mem.tail _ hc, ok⟩

/-- Even if an odd label occurs repeatedly, one distinct slot per demand suffices. -/
theorem inject (slots : List B) (read : A → B → Bool)
    (one : ∀ i j b, read i b = true → read j b = true → i = j)
    (right : ∀ i, odd (read i) slots = true) :
    ∃ f : A → B, (∀ i, f i ∈ slots ∧ read i (f i) = true) ∧
                   ∀ i j, f i = f j → i = j := by
  have ex := fun i => occurs _ _ (right i)
  let f := fun i => Classical.choose (ex i)
  have ok : ∀ i, f i ∈ slots ∧ read i (f i) = true :=
    fun i => Classical.choose_spec (ex i)
  refine ⟨f, ok, ?_⟩
  intro i j eq
  exact one i j (f j) (eq ▸ (ok i).2) (ok j).2

#print axioms noPeriod
#print axioms occurs
#print axioms inject

end AligningTranslatedChoiceFaces
