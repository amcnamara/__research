import SafeFindGrid

namespace SafeFind.Strip

def prev (a x : ℕ) := (if x == 0 then a else x) - 1

variable {a x y r : ℕ} {p : Point}

theorem prev_lt (h : x<a) : prev a x < a := by
  unfold prev
  split <;> omega

theorem plus_prev (h : x<a) : plus a (prev a x) 1 = x := by
  unfold prev plus rem
  by_cases hx : x=0
  · simp [hx, Nat.sub_add_cancel (show 1≤a by omega)]
  · rw [if_neg (by simpa using hx), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt h]

theorem minus_succ (h : x<a) (k : ℕ) :
    minus a x (k+1) = prev a (minus a x k) := by
  have lt : minus a x k < a := Nat.mod_lt _ (Nat.zero_lt_of_lt h)
  have q : plus a (prev a (minus a x k)) (k+1) = x := by
    rw [Nat.add_comm k]
    unfold plus rem
    rw [← Nat.add_assoc,← Nat.mod_add_mod]
    have t := plus_prev lt
    unfold plus rem at t
    rw [t]
    exact plus_minus h k
  exact (congrArg (fun t => minus a t (k+1)) q.symm).trans (minus_plus (prev_lt lt) _)

theorem prev_minus (h : x<a) (k : ℕ) :
    minus a (prev a x) k = prev a (minus a x k) := by
  have m : ∀ i, minus a x (i+1) = minus a (minus a x 1) i := by
    intro i
    have lt : minus a x 1 < a := Nat.mod_lt _ (Nat.zero_lt_of_lt h)
    have sl : minus a (minus a x 1) i < a :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt h)
    have q : plus a (minus a (minus a x 1) i) (i+1) = x := by
      unfold plus rem
      rw [← Nat.add_assoc,← Nat.mod_add_mod]
      have t := plus_minus lt i
      unfold plus rem at t
      rw [t]
      exact plus_minus h 1
    exact (congrArg (fun t => minus a t (i+1)) q.symm).trans (minus_plus sl _)
  have e := (congrArg (fun t => minus a t 1) (plus_prev h).symm).trans
    (minus_plus (prev_lt h) 1)
  rw [← e,← m,minus_succ h]

theorem moved_zero (hy : y<a) (hr : r<a) : minus a y r = 0 ↔ y = r := by
  have f := plus_minus hy r
  have q : plus a 0 r = r := by simp [plus,rem,Nat.mod_eq_of_lt hr]
  constructor
  · intro h
    rw [h,q] at f
    exact f.symm
  · rintro rfl
    simpa only [q] using minus_plus (show 0<a by omega) y

theorem slope (h : x<a) (c : ℕ) :
    c*x + (if x=0 then c*a else 0) = c * prev a x + c := by
  by_cases hx : x=0
  · rw [if_pos hx,hx,Nat.mul_zero,Nat.zero_add,← Nat.mul_succ]
    simp [prev,Nat.sub_add_cancel (show 1≤a by omega)]
  · rw [if_neg hx,Nat.add_zero,← Nat.mul_succ]
    simp [prev,hx,Nat.sub_add_cancel (show 1≤x by omega)]

theorem prev.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => prev (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => prev p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold prev
  find_prog

end SafeFind.Strip
