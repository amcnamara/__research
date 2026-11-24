import PhysicalPnp.ClauseSyndromeFiber

/-! The number of independent signals is certified by the size of their span.
Only live children of a Gaussian split are explored. -/
namespace PhysicalPnp.ClauseSyndrome.Fiber

open scoped symmDiff

def rank : List (Signal r) → ℕ
  | [] => 0
  | a :: xs => if gauss xs a then rank xs else rank xs + 1

theorem rank_excess (xs : List (Signal r)) : rank xs + excess xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : gauss xs a <;> simp [rank,excess,h] <;> omega

theorem span_size (xs : List (Signal r)) : (span xs).card = 2 ^ rank xs := by
  induction xs with
  | nil => simp [rank,span]
  | cons a xs ih =>
    by_cases dep : gauss xs a = true
    · have ha := (gauss_iff ..).mp dep
      have eq : span (a :: xs) = span xs := by
        ext t
        rw [mem_span_cons]
        exact ⟨fun h => h.elim id (fun l => by simpa using span_add xs _ _ ha l), Or.inl⟩
      simpa [rank,dep,eq] using ih
    · have separate : Disjoint (span xs) ((span xs).image (fun s => a ∆ s)) := by
        apply Finset.disjoint_left.mpr
        intro v hv him
        obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp him
        exact dep ((gauss_iff ..).mpr (by simpa [symmDiff_left_comm] using span_add xs _ _ hs hv))
      have inj : Function.Injective (fun s : Signal r => a ∆ s) :=
        fun _ _ eq => by simpa using congrArg (fun v : Signal r => a ∆ v) eq
      simp only [span,Finset.card_union_of_disjoint separate,Finset.card_image_of_injective _ inj,
        ih,rank,dep,Bool.false_eq_true,if_false,pow_succ,Nat.mul_two]

theorem live_work (xs : List (Signal r)) (t : Signal r) (live : gauss xs t=true) :
    (scan xs t).calls ≤ 2*xs.length*(scan xs t).value.length := by
  induction xs generalizing t with
  | nil => simp [scan]
  | cons a xs ih =>
    let row (b : Bool) (s : Signal r) := branch b (gauss xs s) (fun _ => scan xs s)
    have localBound (b : Bool) (s : Signal r) :
        (row b s).calls ≤ 1 + (2*xs.length)*(row b s).value.length := by
      by_cases ok : gauss xs s=true
      · simpa [row,branch,ok,Nat.add_comm] using Nat.add_le_add_right (ih s ok) 1
      · simp [row,branch,ok]
    have pos : 0 < (row false t).value.length + (row true (a ∆ t)).value.length := by
      rw [←List.length_append]
      change 0 < (scan (a::xs) t).value.length
      rw [count,if_pos live]
      exact Nat.pow_pos (by decide)
    have both := Nat.add_le_add (localBound false t) (localBound true (a ∆ t))
    change (row false t).calls + (row true (a ∆ t)).calls ≤
      2*(xs.length+1)*((row false t).value ++ (row true (a ∆ t)).value).length
    rw [List.length_append]
    simp only [Nat.mul_add,Nat.add_mul] at *
    omega

/-- Includes the two unsuccessful tests that can be made at an empty fiber. -/
theorem work (xs : List (Signal r)) (t : Signal r) :
    (scan xs t).calls ≤ 2 + 2*xs.length*2^(excess xs) := by
  by_cases live : gauss xs t=true
  · have h := live_work xs t live
    rw [count,if_pos live] at h
    omega
  · cases xs with
    | nil => simp [scan]
    | cons a xs =>
      have no : t∉span (a::xs) := fun h => live ((gauss_iff ..).mpr h)
      rw [mem_span_cons,not_or] at no
      have left : gauss xs t=false := Bool.eq_false_iff.mpr (fun ok => no.1 ((gauss_iff ..).mp ok))
      have right : gauss xs (a ∆ t)=false := Bool.eq_false_iff.mpr (fun ok => no.2 ((gauss_iff ..).mp ok))
      simp [scan,branch,left,right]

end PhysicalPnp.ClauseSyndrome.Fiber
