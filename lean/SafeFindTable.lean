import SafeFindLists

/-!
A width h binary instance is stored as an explicit h by h table,
including the diagonal and both orders. Storing each table is important.
A closure which re-evaluated all previous projections on each read might
take exponential time.
-/
namespace SafeFind

abbrev Word := List Bool
abbrev Four := (Bool × Bool) × (Bool × Bool)
abbrev Table := List (List Four)
abbrev Relation := ℕ → ℕ → Bool → Bool → Bool

def bit (w : Word) (i : ℕ) : Bool := w.getD i false

def cell (r : Relation) (i j : ℕ) : Four :=
  ((r i j false false, r i j false true),(r i j true false, r i j true true))

def tab (n : ℕ) (r : Relation) : Table :=
  (List.range n).map fun i => (List.range n).map (cell r i)

def noneHere : Four := ((false,false),(false,false))

def entry (t : Table) (i j : ℕ) (u v : Bool) : Bool :=
  let d := ((t.getD i []).getD j noneHere)
  let r := if u then d.2 else d.1
  if v then r.2 else r.1

theorem get_range_map {A : Type} {i n : ℕ} (hi : i<n) (f : ℕ → A) (d : A) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_range,hi]

theorem entry_tab {i j n : ℕ} (hi : i<n) (hj : j<n) (r : Relation) (u v : Bool) :
    entry (tab n r) i j u v = r i j u v := by
  unfold entry tab
  rw [get_range_map hi, get_range_map hj]
  cases u <;> cases v <;> rfl

theorem wt_four (d : Four) : wt d = 4 := rfl

theorem wt_tab (n : ℕ) (r : Relation) : wt (tab n r) ≤ n*(n*5+1) := by
  have row (i : ℕ) : wt ((List.range n).map (cell r i)) ≤ n*5 := by
    simpa only [List.length_range] using
      wt_map_le (List.range n) (cell r i) 4 (fun _ _ => le_rfl)
  simpa only [List.length_range] using
    wt_map_le (List.range n) (fun i => (List.range n).map (cell r i)) (n*5)
      (fun i _ => row i)

def Joint (n : ℕ) (t : Table) (w : Word) : Prop :=
  w.length = n ∧ ∀ i, i<n → ∀ j, j<n → entry t i j (bit w i) (bit w j) = true

def check (n : ℕ) (t : Table) (w : Word) : Bool :=
  (w.length == n) && (List.range n).all fun i =>
    (List.range n).all fun j => entry t i j (bit w i) (bit w j)

@[simp] theorem check_iff (n : ℕ) (t : Table) (w : Word) :
    check n t w = true ↔ Joint n t w := by
  simp [check,Joint]

/-- All required checks involving the coordinate to be removed and a
single selected value. This includes the possible unary restriction. -/
def attach (n : ℕ) (t : Table) (a : Bool) (i : ℕ) (u : Bool) : Bool :=
  entry t n n a a && entry t i n u a && entry t n i a u

def hide (n : ℕ) (t : Table) : Table :=
  tab n fun i j u v =>
    entry t i j u v &&
      ((attach n t false i u && attach n t false j v) ||
       (attach n t true i u && attach n t true j v))

theorem hide_iff {n i j : ℕ} (hi : i < n) (hj : j < n) (t : Table) (u v : Bool) :
    entry (hide n t) i j u v = true ↔ entry t i j u v = true ∧
      ∃ b, attach n t b i u = true ∧ attach n t b j v = true := by
  unfold hide
  rw [entry_tab hi hj]
  simp [Bool.exists_bool]

theorem wt_hide (n : ℕ) (t : Table) : wt (hide n t) ≤ n*(n*5+1) := wt_tab ..

end SafeFind
