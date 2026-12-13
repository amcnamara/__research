import RejectedCubicProjection

/-! The rank calculation for two consecutive address streams followed by
adjacent transpositions. Recurrence and the subfield span of first-stream
differences are explicit premises. The underlying field facts are separate. -/
namespace SwappingCubicSatLabels
open ShortParity RejectedCubicProjection

variable {n m : Nat}

inductive Span (A : Fin m → Mask n) : Mask n → Prop
  | nil : Span A emptyMask
  | gen (j : Fin m) : Span A (A j)
  | add {p q} : Span A p → Span A q → Span A (sx p q)

theorem vanishes {A : Fin m → Mask n} {r h : Mask n}
    (s : Span A r) (each : ∀ j, dot (A j) h = false) : dot r h = false := by
  induction s with
  | nil => simp
  | gen j => exact each j
  | add _ _ a b => rw [dot_sx, a, b]; rfl

def Recurrent (k : Nat) (U : Nat → Mask n) : Prop :=
  ∀ i, Span (fun j : Fin k => U (i+j.val)) (U (i+k))

theorem tail_zero {U : Nat → Mask n} {k : Nat} {h : Mask n}
    (step : Recurrent k U) (init : ∀ i, i < k → dot (U i) h = false) :
    ∀ i, dot (U i) h = false := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases s : i < k
    · exact init i s
    · have rule := step (i-k)
      rw [Nat.sub_add_cancel (by omega : k ≤ i)] at rule
      exact vanishes rule (fun j => ih (i-k+j.val) (by omega))

def place (m i : Nat) :=
  if i < 2*m then i else if i % 2 = 0 then i+1 else i-1

def differences (m : Nat) (A : Nat → Mask n) (j : Fin m) :=
  sx (A (2*m+2*j.val)) (A (2*m+2*j.val+1))

theorem swapped_zero {A B : Nat → Mask n} {h : Mask n}
    (recurs : Recurrent (2*m) (fun i => sx (A i) (B i)))
    (pairs : ∀ i, i < 4*m → dot (sx (A i) (B (place m i))) h = false)
    {v : Mask n} (spans : Span (differences m A) v) : dot v h = false := by
  have all := tail_zero (h := h) recurs (by
    intro i hi
    simpa [place, hi] using pairs i (by omega))
  apply vanishes spans
  intro j
  let k := 2*m+2*j.val
  have step : place m k = k+1 := by
    simp [place, k, show ¬ (2*m+2*j.val < 2*m) by omega,
      show (2*m+2*j.val) % 2 = 0 by omega]
  have p := pairs k (by unfold k; omega)
  have q := all (k+1)
  rw [step, dot_sx] at p
  rw [dot_sx] at q
  change dot (sx (A k) (A (k+1))) h = false
  rw [dot_sx]
  revert p q
  cases dot (A k) h <;> cases dot (A (k+1)) h <;> cases dot (B (k+1)) h <;> decide

theorem rejected_zero {A B : Nat → Mask n} {h : Mask n}
    {L : Nat} {R : Rules L} {T : Cubic L} {x : Mask L} {u : Nat → Mask L}
    (legal : Legal R T) (free : ∀ i, i < 4*m → Free R T (u i))
    (recurs : Recurrent (2*m) (fun i => sx (A i) (B i)))
    (observed : ∀ i, i < 4*m → dot (sx (A i) (B (place m i))) h = dot x (u i))
    (spans : ∀ j, ∃ v, Span (differences m A) v ∧ dot v h = x j)
    (reject : Rejected R x) : x = emptyMask := by
  have pairs : ∀ i, i < 4*m → dot (sx (A i) (B (place m i))) h = false := by
    intro i hi
    rw [observed i hi, rejected_even legal (free i hi) reject]
  funext j
  obtain ⟨v, sv, ev⟩ := spans j
  exact ev.symm.trans (swapped_zero recurs pairs sv)

theorem none_rejected {A B : Nat → Mask n} {h : Mask n}
    {L : Nat} {R : Rules L} {T : Cubic L} {x : Mask L} {u : Nat → Mask L}
    (legal : Legal R T) (free : ∀ i, i < 4*m → Free R T (u i))
    (recurs : Recurrent (2*m) (fun i => sx (A i) (B i)))
    (observed : ∀ i, i < 4*m → dot (sx (A i) (B (place m i))) h = dot x (u i))
    (spans : ∀ j, ∃ v, Span (differences m A) v ∧ dot v h = x j) :
    ¬Rejected R x := by
  intro reject
  have hz := rejected_zero legal free recurs observed spans reject
  apply reject
  exact ⟨T, legal, fun s t => by rw [hz, RejectedCubicProjection.zero]⟩

/- Positive rational masses are cleared by a common denominator.
   For a fixed first symbol, index the second by j, and the third by
   the unique legal continuation at j. A positive gap on a pair
   would be an extra supported triple. -/
theorem strict_sum {ι : Type} (xs : List ι) (a b : ι → Nat)
    (sub : ∀ j ∈ xs, a j ≤ b j) (i : ι) (mem : i ∈ xs) (gap : a i < b i) :
    (xs.map a).sum < (xs.map b).sum := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    have one := sub j (by simp)
    have rest : ∀ k ∈ xs, a k ≤ b k := fun k m => sub k (by simp [m])
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with eq|later
    · subst j
      have weak : (xs.map a).sum ≤ (xs.map b).sum := by
        clear ih sub mem
        induction xs with
        | nil => simp
        | cons z zs step =>
          simp only [List.map_cons, List.sum_cons]
          have fst := rest z (by simp)
          have snd := step (fun k hk => rest k (by simp [hk]))
          omega
      omega
    · have s := ih rest later
      omega

theorem transfer {ι : Type} (xs : List ι) (a b : ι → Nat) (u v : ι → Int)
    (sub : ∀ j ∈ xs, a j ≤ b j) (same : (xs.map a).sum = (xs.map b).sum)
    (support : ∀ j ∈ xs, a j = b j → u j = v j) :
    ∀ j ∈ xs, u j = v j := by
  intro i hi
  apply support i hi
  have one := sub i hi
  exact Nat.le_antisymm one (by
    by_cases lt : a i < b i
    · have impossible := strict_sum xs a b sub i hi lt
      omega
    · omega)

#print axioms tail_zero
#print axioms swapped_zero
#print axioms none_rejected
#print axioms transfer

end SwappingCubicSatLabels
