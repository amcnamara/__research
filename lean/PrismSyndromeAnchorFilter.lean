import Std

/-! Affine schedules and true slots only supply a good trial for the search.
    Each trial itself scores every surviving labelled candidate, counting
    multiple wrong guesses at one position separately. -/
namespace PrismSyndromeAnchorFilter

variable {A S : Type}

def total (xs : List A) (f : A → Nat) := (xs.map f).sum

theorem plus (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem asCount (xs : List A) (f : A → Bool) :
    total xs (fun x => (f x).toNat) = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases v : f a <;> simp [total, v] at * <;> omega

theorem swap (xs : List A) (ss : List S) (f : S → A → Bool) :
    total ss (fun s => (xs.filter (f s)).length) =
      total xs (fun a => (ss.filter (fun s => f s a)).length) := by
  simp only [← asCount]
  induction xs with
  | nil =>
    induction ss with
    | nil => rfl
    | cons s ss ih => simpa [total] using ih
  | cons a xs ih =>
    change total ss (fun s => (f s a).toNat + total xs (fun x => (f s x).toNat)) = _
    rw [plus, ih]
    rfl

theorem bound (xs : List A) (f : A → Nat) (m : Nat) (h : ∀ a ∈ xs, f a ≤ m) :
    total xs f ≤ xs.length*m := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have a1 := h a (by simp)
    have a2 := ih (fun b hb => h b (by simp [hb]))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

theorem findSparse (ss : List S) (f : S → Nat) (g : Nat)
    (h : total ss f < ss.length*g) : ∃ s ∈ ss, f s < g := by
  induction ss with
  | nil => simp [total] at h
  | cons s ss ih =>
    by_cases e : f s < g
    · exact ⟨s, by simp, e⟩
    · have ht : total ss f < ss.length*g := by
        simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
        omega
      obtain ⟨j,k,l⟩ := ih ht
      exact ⟨j, by simp [k], l⟩

theorem score (xs : List A) (good matchAt : A → Bool) :
    ((xs.filter good).filter matchAt).length ≤ (xs.filter matchAt).length ∧
    (xs.filter matchAt).length ≤ ((xs.filter good).filter matchAt).length +
      (xs.filter (fun x => !(good x))).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : good x <;> cases hy : matchAt x <;>
      simp only [List.filter_cons,hx,hy, Bool.not_true, Bool.not_false, if_true,
        Bool.false_eq_true, if_false, List.length_cons] <;> constructor <;> omega

theorem empty (ss : List S) : ss.filter (fun _ => false) = [] := by
  induction ss with
  | nil => rfl
  | cons s ss ih => exact ih

def trim (rel : A → A → Bool) (threshold : Nat) (xs : List A) :=
  xs.filter fun x => decide (threshold ≤ (xs.filter (rel x)).length)

theorem select (xs : List A) (ss : List S) (keep : S → A → Bool) (good : A → Bool)
    (rel : A → A → Bool) (threshold cap misses : Nat)
    (enough : threshold ≤ (xs.filter good).length)
    (trueAgree : ∀ x y, good x = true → good y = true → rel x y = true)
    (falseAgree : ∀ x, good x = false →
      ((xs.filter good).filter (rel x)).length ≤ cap)
    (retain : ∀ s x, good x = true → keep s x = true)
    (hit : ∀ x ∈ xs, good x = false → (ss.filter (fun s => keep s x)).length ≤ misses)
    (budget : xs.length * misses < ss.length * (threshold - cap)) :
    ∃ s ∈ ss, trim rel threshold (xs.filter (keep s)) = xs.filter good := by
  let bad (s : S) (x : A) := !(good x) && keep s x
  have h : total ss (fun s => (xs.filter (bad s)).length) < ss.length * (threshold - cap) := by
    rw [swap]
    refine Nat.lt_of_le_of_lt (bound _ _ misses ?_) budget
    intro x hx
    cases hg : good x with
    | true =>
      have e : ss.filter (fun _ => false) = [] := empty ss
      simp [bad,hg,e]
    | false => simpa [bad,hg] using hit x hx hg
  obtain ⟨s,hs,sparse⟩ := findSparse _ _ _ h
  have eq : (xs.filter (keep s)).filter good = xs.filter good := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    cases hg : good x with
    | true => simp [retain s x hg]
    | false => rfl
  let ys := xs.filter (keep s)
  have badCount : (ys.filter (fun x => !(good x))).length < threshold - cap := by
    unfold ys
    rw [List.filter_filter]
    exact sparse
  refine ⟨s,hs,?_⟩
  change trim rel threshold ys = _
  rw [← eq]
  apply List.filter_congr
  intro x _
  have bounds := score ys good (rel x)
  change ys.filter good = xs.filter good at eq
  rw [eq] at bounds
  cases hx : good x with
  | true =>
    have e : (xs.filter good).filter (rel x) = xs.filter good :=
      List.filter_eq_self.mpr fun y hy => trueAgree x y hx (List.mem_filter.mp hy).2
    rw [e] at bounds
    exact decide_eq_true (by omega)
  | false =>
    have c := falseAgree x hx
    exact decide_eq_false (by omega)

theorem row_slack : 26 * 2000 * (2000 - 73) < 73 * (2000 + (18778 - 1)*73) := by decide
theorem slice_slack : 9250 * (9250 - 283) < 283 * (9250 + (1004 - 1)*283) := by decide

#print axioms select
#print axioms row_slack
#print axioms slice_slack

end PrismSyndromeAnchorFilter
