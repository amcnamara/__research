import GuardSignatureQuadratics

namespace JoiningGuardEvaluations
open WeightedPairPin (total)
open GuardSignatureQuadratics (Word Mon represented term extend)

variable {α β : Type}

def join (x : Word α) (y : Word β) : Word (α ⊕ β) := Sum.elim x y

theorem rectangle (a b c d : Bool) :
    xor (xor (a && c) (a && d)) (xor (b && c) (b && d)) =
      (xor a b && xor c d) := by
  revert a b c d
  decide

private theorem zero (L : List α) : total (fun _ => false) L = false := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [total, ih]

private theorem scale {x : Word α} {L} (h : represented x L) (b : Bool)
    (m : Mon α) : total (fun w => b && term m w) L = (b && term m x) := by
  cases b
  · simpa using zero L
  · simpa using h m

def left : Option (α ⊕ β) → Option α
  | some (.inl a) => some a
  | _ => none

def right : Option (α ⊕ β) → Option β
  | some (.inr a) => some a
  | _ => none

theorem separate (x : Word α) (y : Word β) (m : Mon (α ⊕ β)) :
    term m (join x y) =
      (term (left m.1, left m.2) x && term (right m.1, right m.2) y) := by
  rcases m with ⟨(_|(_|_)),(_|(_|_))⟩ <;>
    simp [join, term, extend, left, right, Bool.and_comm]

private theorem rowTotal (f : α → β → Bool) (L : List α) (K : List β) :
    total (fun p => f p.1 p.2) (L.flatMap fun a => K.map fun b => (a,b)) =
      total (fun a => total (f a) K) L := by
  have app {δ : Type} (g : δ → Bool) (R S : List δ) :
      total g (R ++ S) = xor (total g R) (total g S) := by
    induction R with
    | nil => simp [total]
    | cons d R ih => simp only [List.cons_append, total, ih, Bool.xor_assoc]
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons, total, app, ih]
    have single : total (fun p => f p.1 p.2) (K.map fun b => (a,b)) =
        total (f a) K := by
      clear ih
      induction K with
      | nil => rfl
      | cons b K hk => simp only [List.map, total, hk]
    rw [single]

private theorem mapped {δ : Type} (f : δ → Bool) (g : α → δ) (K : List α) :
    total f (K.map g) = total (fun a => f (g a)) K := by
  induction K with
  | nil => rfl
  | cons a K ih => simp only [List.map, total, ih]

theorem product {x : Word α} {L} {y : Word β} {K}
    (u : represented x L) (v : represented y K) :
    represented (join x y)
      ((L.flatMap fun a => K.map fun b => (a,b)).map fun p => join p.1 p.2) := by
  intro m
  rw [mapped]
  rw [rowTotal (fun a b => term m (join a b))]
  simp only [separate, scale v]
  simpa only [Bool.and_comm] using
    (scale u (term (right m.1, right m.2) y) (left m.1, left m.2))

#print axioms rectangle
#print axioms separate
#print axioms product
end JoiningGuardEvaluations
