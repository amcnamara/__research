import Std

namespace DirectHiddenEdges

abbrev Face := Bool → Bool → Bool

def forbidden (p q : Bool) := p && !q

def mixed (f : Face) :=
  xor (xor (f false false) (f false true)) (xor (f true false) (f true true))

def combine : List Face → Face
  | [] => fun _ _ => false
  | f :: fs => fun p q => xor (f p q) (combine fs p q)

private theorem exchange :
    ∀ a b c d e f g h : Bool,
    xor (xor (xor a e) (xor b f)) (xor (xor c g) (xor d h)) =
    xor (xor (xor a b) (xor c d)) (xor (xor e f) (xor g h)) := by decide

theorem firstMixed (fs : List Face) (h : mixed (combine fs) = true) :
    ∃ f ∈ fs, mixed f = true := by
  induction fs with
  | nil => contradiction
  | cons f tail ih =>
    cases hm : mixed f with
    | true => exact ⟨f, .head _, hm⟩
    | false =>
      have hsum : mixed (combine (f :: tail)) = xor (mixed f) (mixed (combine tail)) :=
        exchange _ _ _ _ _ _ _ _
      rw [hsum, hm] at h
      obtain ⟨g, mem, test⟩ := ih (by simpa using h)
      exact ⟨g, .tail _ mem, test⟩

/-- A surviving mixed summand depends only on this pair. The two unforced
models realize 00 and 11. Lacking a reverse edge also makes 01 legal. -/
theorem direct (fs : List Face)
    (expansion : ∀ i j, combine fs i j = forbidden i j)
    (allowed : ∀ f ∈ fs, mixed f = true →
      f false false = false ∧ f true true = false ∧ f false true = false) :
    ∃ f ∈ fs, ∀ i j, f i j = forbidden i j := by
  have hm : mixed (combine fs) = true := by
    unfold mixed
    rw [expansion, expansion, expansion, expansion]
    rfl
  obtain ⟨f,mem,test⟩ := firstMixed fs hm
  obtain ⟨ff,tt,ft⟩ := allowed f mem test
  have tf : f true false = true := by
    unfold mixed at test
    rw [ff,ft,tt] at test
    cases ha : f true false
    · rw [ha] at test
      contradiction
    · rfl
  refine ⟨f,mem,?_⟩
  intro i j
  cases i <;> cases j <;> first | exact ff | exact ft | exact tf | exact tt

end DirectHiddenEdges

#print axioms DirectHiddenEdges.firstMixed
#print axioms DirectHiddenEdges.direct
