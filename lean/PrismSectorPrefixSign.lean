import Std

namespace PrismSectorPrefixSign

abbrev Pair := Nat × Nat

/-- Count inversions between both endpoints and one later vertex, modulo two. -/
def past (e : Pair) (v : Nat) : Bool :=
  decide (v < e.1) ^^ decide (v < e.2)

def vertices : List Pair → List Nat
  | [] => []
  | (v, w) :: tail => v :: w :: vertices tail

def inversions (e : Pair) : List Nat → Bool
  | [] => false
  | v :: tail => past e v ^^ inversions e tail

theorem insensitive (e : Pair) {s t : List Nat} (perm : s.Perm t) :
    inversions e s = inversions e t := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [inversions, ih]
  | swap x y tail =>
      simp only [inversions]
      cases past e x <;> cases past e y <;> cases inversions e tail <;> decide
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Interleaving parity for pairs in increasing order with distinct endpoints. -/
def crossings (e : Pair) : List Pair → Bool
  | [] => false
  | (u, v) :: rest => (past e u ^^ past e v) ^^ crossings e rest

theorem count_endpoints (e : Pair) (rest : List Pair) :
    crossings e rest = inversions e (vertices rest) := by
  induction rest with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨u, v⟩
      rw [crossings, vertices, inversions, inversions, ih]
      cases past e u <;> cases past e v <;> cases inversions e (vertices rest) <;> decide

theorem vertex_append (p r : List Pair) :
    vertices (p ++ r) = vertices p ++ vertices r := by
  induction p with
  | nil => rfl
  | cons e p ih =>
      rcases e with ⟨u, v⟩
      simp only [List.cons_append, vertices, ih]

def exponent (a : Pair → Bool) : List Pair → Bool
  | [] => false
  | e :: rest => (a e ^^ crossings e rest) ^^ exponent a rest

/-- Computed from just the pinned pairs, the remaining vertex set and the learned signs. -/
def correction (a : Pair → Bool) (s : List Nat) : List Pair → Bool
  | [] => false
  | e :: es => (a e ^^ inversions e (vertices es ++ s)) ^^ correction a s es

theorem factor (a : Pair → Bool) {s : List Nat} (p r : List Pair)
    (h : (vertices r).Perm s) :
    exponent a (p ++ r) = (correction a s p ^^ exponent a r) := by
  induction p with
  | nil => simp [correction]
  | cons e p ih =>
      rw [List.cons_append, exponent, count_endpoints, vertex_append,
          insensitive e (h.append_left (vertices p)), ih, correction]
      generalize (a e ^^ inversions e (vertices p ++ s)) = b
      cases b <;> cases correction a s p <;> cases exponent a r <;> decide

/-- The fit is assumed only for this completed matching. No fit on the punctured graph is used. -/
theorem minor_sign (a : Pair → Bool) (c : Bool) {s : List Nat} (p r : List Pair)
    (h : (vertices r).Perm s) (fit : exponent a (p ++ r) = c) :
    exponent a r = (c ^^ correction a s p) := by
  rw [← fit, factor a p r h]
  cases correction a s p <;> cases exponent a r <;> decide

#print axioms minor_sign

end PrismSectorPrefixSign
