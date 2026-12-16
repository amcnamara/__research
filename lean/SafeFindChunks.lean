import SafeFindOptions

/-! The three bands in one matrix row. Every invocation of trail has
at most eighteen columns, independent of the supplied formula. -/
namespace SafeFind.Print
open TwoIndependentStripReadings
open ProgrammedMatchingStrip

def blank := trail A [empty 1 1 1] A
def blankN (n : ℕ) := (List.range n).flatMap (fun _ => blank)
def lock := trail A resetter A
def beginRow (first : Bool) := if first then lock ++ blank else blankN 5

def distribute (s e v : Bool) :=
  let r := rail v
  trail A (emit (code s e)) A ++ lock ++ blank ++ trail A (U r (r+1) r) A ++
    lock ++ blankN 2

def openTest (s : Bool) := trail A [ProgrammedMatchingStrip.entry s] (flag s false)
def visit (s e b x y : Bool) := trail (flag s x) (test s e b b) (flag s y)
def shut (s : Bool) := trail (flag s true) [finish s] A
def returnBit (b : Bool) :=
  let r := rail b
  blankN 6 ++ trail A (G r r r) A ++ lock ++ blankN 4

@[simp] theorem blank_len : blank.length=1 := rfl
@[simp] theorem blankN_len (n : ℕ) : (blankN n).length=n := by
  simp [blankN,List.length_flatMap,List.map_const']
@[simp] theorem lock_len : lock.length=4 := rfl
@[simp] theorem begin_len (f : Bool) : (beginRow f).length=5 := by cases f <;> rfl
@[simp] theorem dist_len (s e b : Bool) : (distribute s e b).length=18 := by
  simp [distribute,emit,U]
@[simp] theorem in_len (s : Bool) : (openTest s).length=1 := rfl
@[simp] theorem visit_len (s e b x y : Bool) : (visit s e b x y).length=18 := by
  simp [visit,test,left,right,wire]
@[simp] theorem out_len (s : Bool) : (shut s).length=1 := rfl
@[simp] theorem return_len (b : Bool) : (returnBit b).length=18 := by simp [returnBit,G]

theorem walk_range (f : ℕ → Trail) (t : ℕ → PairState) (n : ℕ)
    (h : ∀ i, i<n → Walk (t i) (t (i+1)) (f i)) :
    Walk (t 0) (t n) ((List.range n).flatMap f) := by
  induction n with
  | zero => exact Walk.stay _
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact (ih fun i hi => h i (by omega)).join (h n (by omega))

theorem walk_blank : Walk A A blank := realize pad
theorem walk_N (n : ℕ) : Walk A A (blankN n) :=
  walk_range (fun _ => blank) (fun _ => A) n fun _ _ => walk_blank
theorem walk_lock : Walk A A lock := realize ((reset ..).mpr ⟨rfl,rfl⟩)
theorem walk_start (first : Bool) : Walk A A (beginRow first) := by
  cases first
  · exact walk_N 5
  · exact walk_lock.join walk_blank

theorem nonzero (v : Bool) : rail v ≠ 0 := by cases v <;> decide

theorem walk_dist (s e v : Bool) : Walk A A (distribute s e v) := by
  have one : pass A (emit (code s e)) A := by
    rw [pass,boundary.2.1]
    decide
  have two := (TwoIndependentStripReadings.split (rail v) (rail v+1) (rail v)).mpr
    ⟨nonzero v,rfl,rfl⟩
  exact (((((realize one).join walk_lock).join walk_blank).join
    (realize two)).join walk_lock).join (walk_N 2)

theorem walk_return (v : Bool) : Walk A A (returnBit v) := by
  have ok := (merge (rail v) (rail v) (rail v)).mpr ⟨nonzero v,rfl,rfl⟩
  exact (((walk_N 6).join (realize ok)).join walk_lock).join (walk_N 4)

theorem walk_in (s : Bool) : Walk A (flag s false) (openTest s) :=
  realize ((boundary.2.2 s _ _).1.mpr rfl)
theorem walk_out (s : Bool) : Walk (flag s true) A (shut s) :=
  realize ((boundary.2.2 s _ _).2.mpr rfl)

end SafeFind.Print
