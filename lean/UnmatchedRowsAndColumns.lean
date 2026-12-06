import Std.Tactic

/-! Exact maximum matching after installing a graph on both unmatched shores. -/
namespace UnmatchedRowsAndColumns

abbrev Edge := Nat × Nat
abbrev Graph := Edge → Bool

def Apart (a b : Edge) : Prop := a.1 ≠ b.1 ∧ a.2 ≠ b.2

def Matching (G : Graph) (edges : List Edge) : Prop :=
  edges.Pairwise Apart ∧ ∀ e ∈ edges, G e = true

def Maximum (G : Graph) (edges : List Edge) : Prop :=
  Matching G edges ∧ ∀ other, Matching G other → other.length ≤ edges.length

private theorem split_length {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter f).length + (xs.filter (fun x => !(f x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega

/-- All new edges avoid both endpoints of every edge of the supplied old maximum.
    A maximum of the union consists of the old maximum and a maximum of the new graph. -/
theorem add_on_unmatched (old fresh : Graph) (F H : List Edge)
    (hF : Maximum old F) (hH : Maximum fresh H)
    (unused : ∀ a ∈ F, ∀ b, fresh b = true → Apart a b) :
    Maximum (fun e => old e || fresh e) (F ++ H) := by
  constructor
  · constructor
    · exact List.pairwise_append.mpr ⟨hF.1.1, hH.1.1,
        fun a ha b hb => unused a ha b (hH.1.2 b hb)⟩
    · intro e he
      rcases List.mem_append.mp he with ho | hn
      · simp [hF.1.2 e ho]
      · simp [hH.1.2 e hn]
  · intro other hother
    have old_part : Matching old (other.filter old) :=
      ⟨hother.1.filter old, fun _ h => (List.mem_filter.mp h).2⟩
    have new_part : Matching fresh (other.filter (fun e => !(old e))) := by
      refine ⟨hother.1.filter _, ?_⟩
      intro e he
      obtain ⟨hm, hn⟩ := List.mem_filter.mp he
      have hz : old e = false := (Bool.not_eq_true' _).mp hn
      have hal := hother.2 e hm
      simpa [hz] using hal
    have ho := hF.2 _ old_part
    have hn := hH.2 _ new_part
    have length := split_length old other
    rw [List.length_append]
    omega

#print axioms add_on_unmatched

end UnmatchedRowsAndColumns
