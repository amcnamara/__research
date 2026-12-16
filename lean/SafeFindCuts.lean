import SafeFindPattern

/-! A pass with arbitrary endpoints must respect the reset cuts.
In particular no trajectory can bypass a block by choosing the entry
state of another row. -/
namespace SafeFind.Print
open TwoIndependentStripReadings Strip
open ProgrammedMatchingStrip (boundary code)

variable {s t m : PairState} {u v : List Column} {e f : Bool}
    {x : Cross} {r : F} {k b : ℕ}

theorem splice (s t : PairState) (u v : List Column) :
    pass s (u++v) t ↔ ∃ m, pass s u m ∧ pass m v t := by
  rw [pass,paths,List.foldl_append,distributed,List.contains_iff_mem,List.mem_flatMap]
  simp only [pass,paths,List.contains_iff_mem]

theorem isolate (h : pass s resetter t) : s=A ∧ t=A := (reset ..).mp h

theorem extend (n : ℕ) (h : pass A (pads n) t) : t=A := by
  induction n generalizing t with
  | zero => simpa only [pads,List.replicate_zero,pass,paths,List.foldl_nil,
      List.contains_iff_mem,List.mem_singleton] using h
  | succ n ih =>
    rw [show pads (n+1) = pads n ++ [empty 1 1 1] from List.replicate_succ',
      splice] at h
    obtain ⟨a,p,g⟩ := h
    rw [ih p] at g
    exact (boundary.1 _ _).1.mp g

theorem entry_fixed (h : pass s (leading f) t) (start : f=false → s=A) :
    s=A ∧ t=A := by
  cases f
  · obtain rfl := start rfl
    exact ⟨rfl,extend 5 h⟩
  · obtain ⟨a,p,g⟩ := (splice ..).mp (show pass s (resetter ++ pads 1) t from h)
    obtain ⟨rfl,rfl⟩ := isolate p
    exact ⟨rfl,extend 1 g⟩

def Enters (r : F) (x : Cross) := r ≠ 0 ∧ x.1=r+1 ∧ x.2.1=r
def Leaves (r : F) (x : Cross) := r ≠ 0 ∧ x.2.2.1=r ∧ x.2.2.2=r

theorem first_forces (h : pass s (firstBlock f e r x) t) :
    t=A ∧ Enters r x := by
  simp only [firstBlock,splice] at h
  obtain ⟨t',⟨n,⟨l,⟨m,⟨j,_,a⟩,c⟩,d⟩,b⟩,g⟩ := h
  obtain ⟨rfl,rfl⟩ := isolate b
  obtain ⟨rfl,rfl⟩ := isolate a
  rw [extend 1 c] at d
  exact ⟨extend 2 g,(TwoIndependentStripReadings.split ..).mp d⟩

theorem last_forces (h : pass A (lastBlock r x) t) : t=A ∧ Leaves r x := by
  simp only [lastBlock,splice] at h
  obtain ⟨m,⟨n,⟨i,c,d⟩,a⟩,g⟩ := h
  obtain ⟨rfl,rfl⟩ := isolate a
  rw [extend 6 c] at d
  exact ⟨extend 4 g,(merge ..).mp d⟩

theorem allBlocks (q : ℕ → List Column) (P : ℕ → Prop)
    (step : ∀ i t, pass A (q i) t → t=A ∧ P i)
    (h : pass A ((List.range b).flatMap q) t) : t=A ∧ ∀ i, i<b → P i := by
  induction b generalizing t with
  | zero =>
    refine ⟨?_,by intro i hi; omega⟩
    exact extend 0 h
  | succ b ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,splice] at h
    obtain ⟨m,u,v⟩ := h
    obtain ⟨rfl,all⟩ := ih u
    refine ⟨(step b _ v).1,fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
    · exact all j lt
    · exact (step _ _ v).2

theorem forceA {r : Row} {w : Line} {x : Crossings}
    (h : pass s (rowA k b r f w x) t) (start : f=false → s=A) :
    s=A ∧ t=A ∧ ∀ i, i<b → Enters (w i) (x i) := by
  simp only [rowA,splice] at h
  obtain ⟨m,⟨n,p,q⟩,r'⟩ := h
  obtain ⟨rfl,rfl⟩ := entry_fixed p start
  obtain ⟨rfl,e⟩ := allBlocks _ (fun i => Enters (w i) (x i))
    (fun _ _ h => first_forces h) q
  exact ⟨rfl,extend _ r',e⟩

theorem forceC {w : Line} {x : Crossings} (h : pass A (rowC k b w x) t) :
    t=A ∧ ∀ i, i<b → Leaves (w i) (x i) := by
  simp only [rowC,splice] at h
  obtain ⟨m,⟨n,p,q⟩,r'⟩ := h
  rw [extend _ p] at q
  obtain ⟨rfl,e⟩ := allBlocks _ (fun i => Leaves (w i) (x i))
    (fun _ _ h => last_forces h) q
  exact ⟨extend _ r',e⟩

end SafeFind.Print
