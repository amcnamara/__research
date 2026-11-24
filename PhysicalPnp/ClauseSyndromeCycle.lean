import PhysicalPnp.ClauseSyndrome
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Group.Fin.Basic

/-! Every complete cycle of ternary cells realizes its entire syndrome space.
Each nonempty proper selection misses an explicit element of its own span. -/
namespace PhysicalPnp.ClauseSyndrome.Cycle

open scoped symmDiff

def next (i : Fin (n+1)) : Fin (n+1) := i+1

def cell (i : Fin (n+1)) : Cell (n+1) := ⟨{i},{next i}⟩

def board (n : ℕ) := (List.finRange (n+1)).map cell

def block (s : Signal (n+1)) := (s.sort (·≤·)).map cell

def touched (s : Signal (n+1)) := s ∪ s.image next

def choose (target : Signal (n+1)) (i : Fin (n+1)) : Choice :=
  if i∈target then .left else .off

/-- One independently determined action per public cell. -/
def decode (target : Signal (n+1)) := (List.finRange (n+1)).map (choose target)

private theorem partial_read (is : List (Fin (n+1))) (unique : is.Nodup) (target : Signal (n+1)) :
    reading (is.map cell) (is.map (choose target))=some (is.toFinset∩target) := by
  induction is with
  | nil => simp [reading]
  | cons i is ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp unique
    simp only [List.map_cons,reading,ih nodup,Option.map_some,List.toFinset_cons]
    apply congrArg some
    apply Finset.ext
    intro j
    by_cases hit : i∈target <;> by_cases same : j=i <;>
      simp_all [cell,choose,Cell.read,Finset.mem_symmDiff]

theorem correct (target : Signal (n+1)) : reading (board n) (decode target)=some target := by
  have all_ : (List.finRange (n+1)).toFinset=Finset.univ := by ext i; simp
  simpa [board,decode,all_] using partial_read (List.finRange (n+1)) (List.nodup_finRange _) target

theorem probes (target : Signal (n+1)) : (decode target).length=n+1 := by simp [decode]

/-- Dense target input makes the flag list with one indexed bit read per site. -/
def decodeBits (x : Vector Bool (n+1)) : List Choice :=
  (List.finRange (n+1)).map (fun i=>if x.get i then .left else .off)

theorem correct_bits (x : Vector Bool (n+1)) : reading (board n) (decodeBits x)=
    some (Finset.univ.filter (fun i=>x.get i)) := by
  have eq : decodeBits x=decode (Finset.univ.filter (fun i=>x.get i)) := by
    apply List.map_congr_left
    intro i _
    simp [choose]
  rw [eq,correct]

theorem all_targets (target : Signal (n+1)) : target∈outputs (board n) :=
  (reachable ..).mpr ⟨decode target,correct target⟩

theorem global (n : ℕ) : outputs (board n)=Finset.univ := Finset.eq_univ_of_forall all_targets

private theorem output_weight (is : List (Fin (n+1))) (y : Signal (n+1))
    (attain : y∈outputs (is.map cell)) : y.card≤is.length := by
  induction is generalizing y with
  | nil => simpa [outputs] using attain
  | cons i is ih =>
    obtain ⟨a,ok⟩ := (mem_cons ..).mp attain
    let d := (cell i).read a
    have one : d.card≤1 := by cases a <;> simp [d,cell,Cell.read]
    have small := ih (d ∆ y) ok
    have sub : (d ∆ (d ∆ y)) ⊆ (d ∪ (d ∆ y)) := by
      intro j hj
      rcases Finset.mem_symmDiff.mp hj with ⟨h,_⟩|⟨h,_⟩
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    have add := (Finset.card_le_card sub).trans
      (Finset.card_union_le d (d ∆ y))
    simp only [symmDiff_symmDiff_cancel_left] at add
    simp only [List.length_cons]
    omega

/-- Some directed edge leaves every nontrivial proper site set of a cycle. -/
theorem exits (s : Signal (n+1)) (nonempty : s.Nonempty) (proper : s≠Finset.univ) :
    ∃i∈s,next i∉s := by
  by_contra! closed
  obtain ⟨i,hi⟩ := nonempty
  have steps (k : ℕ) : i+(k : Fin (n+1))∈s := by
    induction k with
    | zero => simpa using hi
    | succ k ih => simpa [next,Nat.cast_succ,add_assoc] using closed _ ih
  apply proper (Finset.eq_univ_of_forall (fun j=>?_))
  simpa [add_comm i] using steps (j-i).val

theorem more_touched (s : Signal (n+1)) (nonempty : s.Nonempty) (proper : s≠Finset.univ) :
    s.card<(touched s).card := by
  obtain ⟨i,inside,outside⟩ := exits s nonempty proper
  have hit : next i∈touched s := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,inside,rfl⟩)
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.subset_union_left |>.mpr ⟨_,hit,outside⟩)

private theorem single_column (is : List (Fin (n+1))) (i : Fin (n+1)) (hi : i∈touched is.toFinset) :
    {i}∈columns (is.map cell) := by
  obtain left|right := Finset.mem_union.mp hi
  · exact List.mem_flatMap.mpr ⟨cell i,List.mem_map.mpr ⟨i,List.mem_toFinset.mp left,rfl⟩,by simp [cell]⟩
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp right
    exact List.mem_flatMap.mpr ⟨cell j,List.mem_map.mpr ⟨j,List.mem_toFinset.mp hj,rfl⟩,by simp [cell]⟩

theorem span_in_order (is : List (Fin (n+1))) : touched is.toFinset∈span (columns (is.map cell)) := by
  have sub (t : Signal (n+1)) (ht : t⊆touched is.toFinset) : t∈span (columns (is.map cell)) := by
    induction t using Finset.induction_on with
    | empty => exact zero_span _
    | @insert j t fresh ih =>
      have head := generator _ _ (single_column is j (ht (Finset.mem_insert_self ..)))
      have tail := ih (Finset.Subset.trans (Finset.subset_insert ..) ht)
      have all_ := span_add _ _ _ head tail
      have add : ({j} : Signal (n+1)) ∆ t=insert j t := by
        ext i
        by_cases eq : i=j <;> simp_all [Finset.mem_symmDiff]
      rwa [add] at all_
  exact sub _ (Finset.Subset.refl _)

theorem touched_span (s : Signal (n+1)) : touched s∈span (columns (block s)) := by
  simpa only [Finset.sort_toFinset,block] using span_in_order (s.sort (·≤·))

/-- A proposed block can present its cells in any order. Each physical cell
must occur at most once in the block. -/
theorem missed_in_order (is : List (Fin (n+1))) (unique : is.Nodup)
    (nonempty : is.toFinset.Nonempty) (proper : is.toFinset≠Finset.univ) :
    touched is.toFinset∈span (columns (is.map cell)) ∧ touched is.toFinset∉outputs (is.map cell) := by
  refine ⟨span_in_order is,?_⟩
  intro hit
  have limit := output_weight is _ hit
  have more := more_touched is.toFinset nonempty proper
  rw [List.toFinset_card_of_nodup unique] at more
  omega

theorem missed (s : Signal (n+1)) (nonempty : s.Nonempty) (proper : s≠Finset.univ) :
    touched s∈span (columns (block s)) ∧ touched s∉outputs (block s) := by
  refine ⟨touched_span s,?_⟩
  intro hit
  have limit : (touched s).card≤s.card := by simpa using output_weight (s.sort (·≤·)) _ hit
  exact (Nat.not_le_of_gt (more_touched s nonempty proper)) limit

theorem small_blocks (n k : ℕ) (small : k<n+1) (s : Signal (n+1)) (nonempty : s.Nonempty)
    (budget : s.card≤k) : ¬span (columns (block s))⊆outputs (block s) := by
  have proper : s≠Finset.univ := by intro h; simp [h] at budget; omega
  exact fun h=> (missed s nonempty proper).2 (h (touched_span s))

end PhysicalPnp.ClauseSyndrome.Cycle
