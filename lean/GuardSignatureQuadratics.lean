import WeightedPairPin

/- Prepending the same bit preserves a dependence of evaluations through
degree two. A readout can be specified after choosing a basis. -/
namespace GuardSignatureQuadratics

open WeightedPairPin (total linear)

abbrev Word (α : Type) := α → Bool
abbrev Mon (α : Type) := Option α × Option α
variable {α : Type}

def extend (b : Bool) (x : Word α) : Word (Option α)
  | none => b
  | some i => x i

def term (m : Mon α) (x : Word α) : Bool :=
  extend true x m.1 && extend true x m.2

def represented (x : Word α) (L : List (Word α)) :=
  ∀ m, total (term m) L = term m x

private theorem mapped {β : Type} (g : α → β) (f : β → Bool) (L : List α) :
    total f (L.map g) = total (fun x => f (g x)) L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map, total, ih]

private theorem vanish (L : List α) : total (fun _ => false) L = false := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [total, ih]

theorem prepend {x : Word α} {L : List (Word α)} (h : represented x L)
    (b : Bool) : represented (extend b x) (L.map (extend b)) := by
  rintro ⟨i,j⟩
  rw [mapped]
  have r (i j : Option α) := h (i,j)
  unfold term at r ⊢
  rcases i with _|(_|i) <;> rcases j with _|(_|j) <;> cases b <;>
    simp only [extend, Bool.false_and, Bool.and_false, vanish] <;>
    first | exact r none none | exact r none (some j) | exact r (some i) none
          | exact r (some i) (some j)

def read : List (Mon α) → Word α → Bool
  | [], _ => false
  | m :: R, x => xor (term m x) (read R x)

theorem sum {x : Word α} {L : List (Word α)} (h : represented x L)
    (R : List (Mon α)) : total (read R) L = read R x := by
  induction R with
  | nil => exact vanish L
  | cons m R ih =>
    change total (fun w => xor (term m w) (read R w)) L = xor _ _
    rw [linear, h m, ih]

private theorem existsHit (f : α → Bool) (L : List α) (h : total f L = true) :
    ∃ a ∈ L, f a = true := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    cases eq : f a with
    | true => exact ⟨a, .head _, eq⟩
    | false =>
      obtain ⟨z, hz, p⟩ := ih (by simpa [total, eq] using h)
      exact ⟨z, .tail _ hz, p⟩

theorem hit {x : Word α} {L : List (Word α)} (h : represented x L)
    (R : List (Mon α)) (p : read R x = true) : ∃ y ∈ L, read R y = true :=
  existsHit (read R) L ((sum h R).trans p)

#print axioms prepend
#print axioms sum
#print axioms hit

end GuardSignatureQuadratics
