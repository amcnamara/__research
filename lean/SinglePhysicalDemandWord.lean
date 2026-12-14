import Std

namespace SinglePhysicalDemandWord

def weight : List Bool → Nat
  | [] => 0
  | a :: xs => (if a then 1 else 0) + weight xs

def down : List Bool → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => (b = true → a = true) ∧ down (b :: xs)

theorem tailDown {a : Bool} {xs : List Bool} (h : down (a :: xs)) : down xs := by
  cases xs with
  | nil => trivial
  | cons b ys => exact h.2

theorem noLaterOne (xs : List Bool) (h : down (false :: xs)) : weight xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | false => simpa [weight] using ih h.2
    | true => exact Bool.noConfusion (h.1 rfl)

theorem canonical (xs ys : List Bool) (hx : down xs) (hy : down ys)
    (l : xs.length = ys.length) (e : weight xs = weight ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at l
    | cons b ys =>
      have t : a = b := by
        cases a <;> cases b
        · rfl
        · simp [weight,noLaterOne _ hx] at e
          omega
        · simp [weight,noLaterOne _ hy] at e
        · rfl
      subst b
      simp only [weight,Nat.add_left_cancel_iff] at e
      simp only [List.length_cons,Nat.succ.injEq] at l
      rw [ih ys (tailDown hx) (tailDown hy) l e]

theorem link (xs ys : List Bool) (q : Nat) (hx : down xs) (hy : down ys)
    (l : xs.length = ys.length) (u : weight xs < q) (v : weight ys < q)
    (h : weight xs % q = weight ys % q) : xs = ys := by
  rw [Nat.mod_eq_of_lt u, Nat.mod_eq_of_lt v] at h
  exact canonical xs ys hx hy l h

/-- Hold one true literal of a clause, depending on site j only.
    If either of two single toggles kills the entire clause, the
    two toggles must be at that very same site. -/
theorem singleLoss {ι : Type} [DecidableEq ι] (i j k : ι)
    (eval : Bool → Bool) (trueAtBase : eval false = true)
    (a : eval (decide (i=j)) = false)
    (b : eval (decide (k=j)) = false) : i=k := by
  have p : i=j := by
    by_cases hn : i = j
    · exact hn
    · simp [hn,trueAtBase] at a
  have q : k=j := by
    by_cases hn : k = j
    · exact hn
    · simp [hn,trueAtBase] at b
  exact p.trans q.symm

#print axioms noLaterOne
#print axioms canonical
#print axioms link
#print axioms singleLoss
end SinglePhysicalDemandWord
