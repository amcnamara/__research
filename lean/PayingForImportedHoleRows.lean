import Init

namespace PayingForImportedHoleRows

/- A list of surviving pigeons will be appended to a closed list of retired
   pigeons. Count the neighbours of multiplicity exactly one, excluding
   either just the imported holes, or every hole used in the restriction. -/

variable {L R : Type}

def count (p : R → Bool) : List R → Nat
  | [] => 0
  | h :: t => (if p h then 1 else 0) + count p t

theorem split (H : List R) (p q r : R → Bool)
    (pointwise : ∀ h, p h = true → q h = true ∨ r h = true) :
    count p H ≤ count q H + count r H := by
  induction H with
  | nil => simp [count]
  | cons h H ih =>
    have v := pointwise h
    simp only [count]
    cases hp : p h <;> cases hq : q h <;> cases hr : r h <;>
      simp [hp,hq,hr] at v ⊢ <;> omega

def bd (E : L → R → Bool) (blocked : R → Bool) (S : List L) (h : R) :=
  !blocked h && (count (fun l => E l h) S == 1)

theorem appendCount (p : L → Bool) (S T : List L) :
    count p (S ++ T) = count p S + count p T := by
  induction S with
  | nil => simp [count]
  | cons h S ih => simp only [List.cons_append,count,ih]; omega

/-- Each consumed hole is imported or meets a retired pigeon from S. -/
theorem unionBound (H : List R) (E : L → R → Bool)
    (W U : R → Bool) (S T : List L)
    (used : ∀ h, U h = true → W h = true ∨ 0 < count (fun l => E l h) S) :
    count (bd E W (S ++ T)) H ≤
      count (bd E W S) H + count (bd E U T) H := by
  apply split
  intro h hh
  simp [bd,appendCount] at hh ⊢
  have p := used h
  cases hw : W h <;> cases hu : U h <;> simp [hw,hu] at p hh ⊢ <;> omega

/-- A maximal small list S has lost less than the requested expansion
    a/b outside W. Every allowable disjoint extension hits the threshold.
    It does not matter which other left vertices the matching consumes. -/
theorem preserved (H : List R) (E : L → R → Bool)
    (W U : R → Bool) (S T : List L) (a b : Nat)
    (used : ∀ h, U h = true → W h = true ∨ 0 < count (fun l => E l h) S)
    (small : b * count (bd E W S) H ≤ a * S.length)
    (maximal : a * (S ++ T).length ≤ b * count (bd E W (S ++ T)) H) :
    a * T.length ≤ b * count (bd E U T) H := by
  have h := Nat.mul_le_mul_left b (unionBound H E W U S T used)
  rw [Nat.mul_add] at h
  rw [List.length_append,Nat.mul_add] at maximal
  omega

theorem price (H : List R) (E : L → R → Bool) (W : R → Bool)
    (S : List L) (a b c : Nat)
    (small : b * count (bd E W S) H ≤ a * S.length)
    (initial : c * S.length ≤ b * count (bd E (fun _ => false) S) H) :
    c * S.length ≤ a * S.length + b * count W H := by
  have h := Nat.mul_le_mul_left b
    (split H (bd E (fun _ => false) S) (bd E W S) W (by
      intro u hu
      cases hw : W u <;> simp [bd,hw] at hu ⊢ <;> assumption))
  rw [Nat.mul_add] at h
  omega

#print axioms unionBound
#print axioms preserved
#print axioms price
end PayingForImportedHoleRows
