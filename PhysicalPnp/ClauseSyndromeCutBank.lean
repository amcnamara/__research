import PhysicalPnp.ClauseSyndromeReader
import Mathlib.Tactic.Linarith

/-! A sparse radix pass retains one legal cell history per distinct parity vector.
Empty buckets stop immediately, including when many public coordinates remain. -/
namespace PhysicalPnp.ClauseSyndrome.Cut

structure Entry (r : ℕ) where
  key : Signal r
  history : List Choice

structure Bank (r : ℕ) where
  rows : List (Entry r)
  work : ℕ

private def bit (i : Fin r) (e : Entry r) := decide (i∈e.key)

/-- At most one pass over a bucket per coordinate; the terminal bucket stores its first row.
The charge permits a linear scan of a finite support at each membership probe. -/
def radix : List (Fin r) → List (Entry r) → Bank r
  | _, [] => ⟨[],1⟩
  | [], x::_ => ⟨[x],1⟩
  | i::is, x::xs =>
    let rows := x::xs
    let buckets := rows.partition (bit i)
    let yes := radix is buckets.1
    let no := radix is buckets.2
    ⟨yes.rows ++ no.rows, yes.work + no.work + 6*(r+1)*rows.length⟩

private theorem yes_mem (i : Fin r) (xs : List (Entry r)) (e : Entry r) :
    e∈(xs.partition (bit i)).1 ↔ e∈xs ∧ i∈e.key := by simp [bit]

private theorem no_mem (i : Fin r) (xs : List (Entry r)) (e : Entry r) :
    e∈(xs.partition (bit i)).2 ↔ e∈xs ∧ i∉e.key := by simp [bit]

theorem radix_mem (is : List (Fin r)) (xs : List (Entry r)) {e : Entry r}
    (h : e∈(radix is xs).rows) : e∈xs := by
  induction is generalizing xs with
  | nil => cases xs <;> simp_all [radix]
  | cons i is ih =>
    cases xs with
    | nil => simp [radix] at h
    | cons x xs =>
      rcases List.mem_append.mp h with yes|no
      · exact ((yes_mem ..).mp (ih _ yes)).1
      · exact ((no_mem ..).mp (ih _ no)).1

theorem radix_rep (is : List (Fin r)) (xs : List (Entry r)) (e : Entry r) (h : e∈xs) :
    ∃ a∈(radix is xs).rows, ∀ i∈is, i∈e.key ↔ i∈a.key := by
  induction is generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at h
    | cons x xs => exact ⟨x,by simp [radix],by simp⟩
  | cons i is ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      let rows := x::xs
      by_cases hi : i∈e.key
      · obtain ⟨a,mem,agree⟩ := ih _ ((yes_mem i rows e).mpr ⟨h,hi⟩)
        have ha := ((yes_mem ..).mp (radix_mem _ _ mem)).2
        exact ⟨a,List.mem_append_left _ mem,by simpa [hi,ha] using agree⟩
      · obtain ⟨a,mem,agree⟩ := ih _ ((no_mem i rows e).mpr ⟨h,hi⟩)
        have ha := ((no_mem ..).mp (radix_mem _ _ mem)).2
        exact ⟨a,List.mem_append_right _ mem,by simpa [hi,ha] using agree⟩

theorem radix_unique (is : List (Fin r)) (xs : List (Entry r)) :
    ((radix is xs).rows.map Entry.key).Nodup := by
  induction is generalizing xs with
  | nil => cases xs <;> simp [radix]
  | cons i is ih =>
    cases xs with
    | nil => simp [radix]
    | cons x xs =>
      rw [radix,List.map_append,List.nodup_append]
      refine ⟨ih _,ih _,?_⟩
      intro t ht hs
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp hs
      have aa := ((yes_mem ..).mp (radix_mem _ _ ha)).2
      have bb := ((no_mem ..).mp (radix_mem _ _ hb)).2
      exact bb (eq.symm ▸ aa)

private theorem partition_lengths {α : Type*} (xs : List α) (p : α→Bool) :
    (xs.partition p).1.length + (xs.partition p).2.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.partition_eq_filter_filter] at ih ⊢
    cases h:p x <;> simp only [List.filter_cons,Function.comp_apply,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega

theorem radix_work (is : List (Fin r)) (xs : List (Entry r)) :
    (radix is xs).work ≤ 1 + 8*(r+1)*is.length*xs.length := by
  induction is generalizing xs with
  | nil => cases xs <;> simp [radix]
  | cons i is ih =>
    cases xs with
    | nil => simp [radix]
    | cons x xs =>
      let rows := x::xs
      have hy := ih (rows.partition (bit i)).1
      have hn := ih (rows.partition (bit i)).2
      have lens := partition_lengths rows (bit i)
      change _ + _ + 6*(r+1)*rows.length ≤ 1+8*(r+1)*(is.length+1)*rows.length
      have sum := Nat.add_le_add hy hn
      have id : 1+8*(r+1)*is.length*(rows.partition (bit i)).1.length +
          (1+8*(r+1)*is.length*(rows.partition (bit i)).2.length) =
          2+8*(r+1)*is.length*rows.length := by rw [←lens]; ring
      rw [id] at sum
      have pos : 0 < rows.length := by simp [rows]
      nlinarith only [sum,pos,Nat.succ_le_of_lt pos,Nat.zero_le (r*rows.length)]

def compact (xs : List (Entry r)) := radix (List.finRange r) xs

theorem compact_rep (xs : List (Entry r)) (e : Entry r) (mem : e∈xs) :
    ∃ a∈(compact xs).rows, a.key=e.key := by
  obtain ⟨a,ha,agree⟩ := radix_rep (List.finRange r) xs e mem
  exact ⟨a,ha,Finset.ext fun i => (agree i (List.mem_finRange i)).symm⟩

end PhysicalPnp.ClauseSyndrome.Cut
