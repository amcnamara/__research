import Std

/-! Face deficits for a Boolean word on two partitions of the same incidence multiset. -/
namespace ExactCoverFaces

def totalLoad (word : α → Bool) (regions : List (List α)) : Nat :=
  regions.flatten.countP word

def emptyCount (word : α → Bool) : List (List α) → Nat
  | [] => 0
  | f :: fs => emptyCount word fs + (if f.countP word = 0 then 1 else 0)

theorem short_dichotomy (word : α → Bool) (short : List (List α))
    (atMostOne : ∀ f ∈ short, f.countP word ≤ 1) :
    emptyCount word short + totalLoad word short = short.length := by
  induction short with
  | nil => simp [emptyCount, totalLoad]
  | cons f fs ih =>
    have bound := atMostOne f (by simp)
    have rest := ih (fun g h => atMostOne g (by simp [h]))
    have addLoad : totalLoad word (f :: fs) = f.countP word + totalLoad word fs := by
      simp [totalLoad, List.countP_append]
    have addEmpty : emptyCount word (f :: fs) =
        emptyCount word fs + (if f.countP word = 0 then 1 else 0) := rfl
    rw [addEmpty, addLoad, List.length_cons]
    split <;> omega

/-- The empty-face budget after exposing all exceptional face values and signed row loads. -/
theorem exceptional_budget (word : α → Bool) (rows short exceptional : List (List α))
    (incidences : rows.flatten.Perm (short ++ exceptional).flatten)
    (atMostOne : ∀ f ∈ short, f.countP word ≤ 1) :
    emptyCount word short + totalLoad word rows =
      short.length + totalLoad word exceptional := by
  have equalLoad : totalLoad word rows = totalLoad word short + totalLoad word exceptional := by
    simpa [totalLoad, List.flatten_append, List.countP_append] using
      List.Perm.countP_eq word incidences
  have splitLoad := short_dichotomy word short atMostOne
  omega

theorem exact_rows (word : α → Bool) (rows : List (List α))
    (exactOne : ∀ r ∈ rows, r.countP word = 1) : totalLoad word rows = rows.length := by
  induction rows with
  | nil => simp [totalLoad]
  | cons r rs ih =>
    have first := exactOne r (by simp)
    have rest := ih (fun s h => exactOne s (by simp [h]))
    simp [totalLoad, List.countP_append] at rest ⊢
    omega

/-- On the sphere the Euler surplus is two. On a closed hexagonal torus it is zero. -/
theorem surface_deficit (word : α → Bool) (rows faces : List (List α)) (surplus : Nat)
    (incidences : rows.flatten.Perm faces.flatten)
    (exactOne : ∀ r ∈ rows, r.countP word = 1)
    (atMostOne : ∀ f ∈ faces, f.countP word ≤ 1)
    (euler : faces.length = rows.length + surplus) :
    emptyCount word faces = surplus := by
  have budget := exceptional_budget word rows faces [] (by simpa using incidences) atMostOne
  have rowLoad := exact_rows word rows exactOne
  have nothing : totalLoad word ([] : List (List α)) = 0 := by simp [totalLoad]
  omega

end ExactCoverFaces
