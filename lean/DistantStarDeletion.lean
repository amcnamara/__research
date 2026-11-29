import DistantStarForestCount

/-! Parity of actual exterior occurrence lists after subtracting all chosen
center marks. Disjoint supports are required of the residual connected pieces. -/
namespace DistantStar

def boundary (xs : List Nat) (x : Nat) := xs.count x % 2
def Enclosed (xs : List Nat) (query : Nat → Prop) := ∀ x, ¬query x → boundary xs x = 0
def Separate (a b : List Nat) := ∀ x ∈ a, x ∉ b

/-- This establishes the small-piece alternative used by central_projection.
The distance theorem gives at most one hit for far centers. Three disjoint
query stars also suffice whenever the nonempty joint region is a forest. -/
theorem sparse_piece_escapes (piece : List Mark) (queried : List Star)
    (outside hit : List Nat) (query : Nat → Prop)
    (arity : ∀ s ∈ queried, s.rows.length = 30)
    (forest : ForestOrder (piece.flatMap Mark.edges ++ queried.flatMap Star.edges)
      (piece.flatMap Mark.inside ++ queried.flatMap Star.nodes ++ outside.map Node.exterior))
    (distinct : (outside ++ hit).Nodup) (onePer : hit.length = queried.length)
    (used : ∀ x ∈ outside, x ∈ piece.flatMap Mark.sites)
    (outsideQuery : ∀ x ∈ outside, ¬query x)
    (hit_used : ∀ x ∈ hit, x ∈ piece.flatMap Mark.sites)
    (few : queried.length < 2*piece.length+2) : ¬Enclosed (piece.flatMap Mark.sites) query := by
  intro enclosed
  have bound := required_touches piece queried outside hit arity forest distinct onePer used
    (fun x hx => enclosed x (outsideQuery x hx)) hit_used
  omega

private theorem missing_count (xs : List Nat) (x : Nat) (h : x ∉ xs) : xs.count x = 0 :=
  List.count_eq_zero_of_not_mem h

theorem count_own_piece (pieces : List (List Nat)) (sep : pieces.Pairwise Separate)
    (hp : p ∈ pieces) (hx : x ∈ p) : pieces.flatten.count x = p.count x := by
  induction pieces with
  | nil => cases hp
  | cons a tail ih =>
    obtain ⟨away, rest⟩ := List.pairwise_cons.mp sep
    rw [List.flatten_cons, List.count_append]
    rcases List.mem_cons.mp hp with eq | latter
    · subst p
      have none : x ∉ tail.flatten := by
        intro h; obtain ⟨b, hb, hit⟩ := List.mem_flatten.mp h
        exact away b hb x hx hit
      simp [missing_count _ _ none]
    · have none : x ∉ a := fun ha => away p latter x ha hx
      simp [missing_count _ _ none, ih rest latter]

/-- Applies to a representative chosen separately for each global dual vector.
Deleting its selected center rows changes nothing outside the observed union. -/
theorem enclosed_after_deletion (central : List Nat) (pieces : List (List Nat))
    (query : Nat → Prop) (centralInside : ∀ x ∈ central, query x)
    (globalCheck : Enclosed (central ++ pieces.flatten) query)
    (sep : pieces.Pairwise Separate) (hp : p ∈ pieces) : Enclosed p query := by
  intro x out
  by_cases hx : x ∈ p
  · have miss : x ∉ central := fun hc => out (centralInside x hc)
    have allEven := globalCheck x out
    simpa [boundary, List.count_append, missing_count _ _ miss,
      count_own_piece pieces sep hp hx] using allEven
  · simp [boundary, missing_count _ _ hx]

theorem ignored_zero (p : List Nat) (query : Nat → Prop)
    (away : ∀ x ∈ p, ¬query x) (enclosed : Enclosed p query) : ∀ x, boundary p x = 0 := by
  intro x; by_cases present : x ∈ p
  · exact enclosed x (away x present)
  · simp [boundary, missing_count _ _ present]

/-- Every small nonempty piece has an outside odd site; every ignored piece
is disjoint from the observed sites. Both alternatives leave its contribution zero. -/
theorem central_projection (central : List Nat) (pieces : List (List Nat))
    (query : Nat → Prop) (centralInside : ∀ x ∈ central, query x)
    (globalCheck : Enclosed (central ++ pieces.flatten) query) (sep : pieces.Pairwise Separate)
    (cert : ∀ p ∈ pieces, (∀ x ∈ p, ¬query x) ∨ ¬Enclosed p query) :
    ∀ x, boundary (central ++ pieces.flatten) x = boundary central x := by
  intro x
  by_cases used : x ∈ pieces.flatten
  · obtain ⟨p, hp, px⟩ := List.mem_flatten.mp used
    have enclosed := enclosed_after_deletion central pieces query centralInside globalCheck sep hp
    have away := (cert p hp).resolve_right (fun bad => bad enclosed)
    have zero := ignored_zero p query away enclosed x
    rw [boundary, List.count_append, count_own_piece pieces sep hp px]
    unfold boundary at zero ⊢
    omega
  · simp [boundary, List.count_append, missing_count _ _ used]

/-- Two genuine four-site masks sharing three sites already force a nonlocal
two-site parity, although either single mask has nonempty hidden support. -/
theorem shared_three_control :
    Enclosed ([0,1,2,3] ++ [0,1,2,4]) (fun x => x=3 ∨ x=4) ∧
    ¬Enclosed [0,1,2,3] (fun x => x=3 ∨ x=4) ∧
    ¬Enclosed [0,1,2,4] (fun x => x=3 ∨ x=4) ∧
    boundary ([0,1,2,3] ++ [0,1,2,4]) 3 = 1 ∧
    boundary ([0,1,2,3] ++ [0,1,2,4]) 4 = 1 := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro x out
    by_cases a : x=0 <;> by_cases b : x=1 <;> by_cases c : x=2
    all_goals first | subst x; decide | skip
    have d : 3 ≠ x := fun eq => out (Or.inl eq.symm)
    have e : 4 ≠ x := fun eq => out (Or.inr eq.symm)
    simp [boundary, List.count_cons, Ne.symm a, Ne.symm b, Ne.symm c, d,e]
  · intro h; have impossible := h 0 (by decide); contradiction
  · intro h; have impossible := h 0 (by decide); contradiction

#print axioms enclosed_after_deletion
#print axioms sparse_piece_escapes
#print axioms central_projection
#print axioms shared_three_control
end DistantStar
