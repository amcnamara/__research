import Std

/-! A translated line product of odd mass gives an origin product of odd mass.
The weights include all observed outcomes. No assumption on their fiber size. -/
namespace OriginLineParity

variable {I S X : Type}

def mass (xs : List X) (f : X → Bool) : Bool :=
  xs.foldr (fun x t => f x ^^ t) false

theorem linear (xs : List X) (f g : X → Bool) :
    mass xs (fun x => f x ^^ g x) = (mass xs f ^^ mass xs g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x ^^ g x ^^ mass xs (fun y => f y ^^ g y)) =
      ((f x ^^ mass xs f) ^^ (g x ^^ mass xs g))
    rw [ih]
    simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

theorem empty (xs : List X) : mass xs (fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (false ^^ mass xs (fun _ => false)) = false
    rw [ih]
    rfl

variable [DecidableEq S]

def pair (a b x : S) := decide (x = a) ^^ decide (x = b)

theorem translate (a b o x : S) : pair a b x = (pair o a x ^^ pair o b x) := by
  unfold pair
  cases decide (x = a) <;> cases decide (x = b) <;> cases decide (x = o) <;> rfl

def oddBox (xs : List (I → S)) (w : (I → S) → Bool)
    (rows : List (I × S × S)) : Bool :=
  mass xs fun x => w x && rows.all fun r => pair r.2.1 r.2.2 (x r.1)

theorem move (xs : List (I → S)) (rows : List (I × S × S))
    (w : (I → S) → Bool) (i : I) (a b : S) :
    oddBox xs w ((i,a,b) :: rows) =
    oddBox xs (fun x => w x && pair a b (x i)) rows := by
  simp only [oddBox, List.all_cons, Bool.and_assoc]

theorem split (xs : List (I → S)) (rows : List (I × S × S))
    (w : (I → S) → Bool) (i : I) (a b o : S) :
    oddBox xs w ((i,a,b) :: rows) =
    (oddBox xs w ((i,o,a) :: rows) ^^ oddBox xs w ((i,o,b) :: rows)) := by
  unfold oddBox
  rw [← linear]
  apply congrArg
  funext x
  simp only [List.all_cons]
  rw [translate a b o]
  cases w x <;> cases pair o a (x i) <;> cases pair o b (x i) <;> simp

theorem origin (xs : List (I → S)) (o : S) (rows : List (I × S × S))
    (w : (I → S) → Bool) (h : oddBox xs w rows = true) :
    ∃ vs : List (I × S × S), vs.map Prod.fst = rows.map Prod.fst ∧
      (∀ r ∈ vs, r.2.1 = o ∧ r.2.2 ≠ o) ∧ oddBox xs w vs = true := by
  induction rows generalizing w with
  | nil => exact ⟨[], rfl, by simp, h⟩
  | cons r rows ih =>
    obtain ⟨i,a,b⟩ := r
    rw [split xs rows w i a b o] at h
    have choose : ∃ v, oddBox xs w ((i,o,v)::rows) = true := by
      cases e : oddBox xs w ((i,o,a)::rows) with
      | true => exact ⟨a,e⟩
      | false => exact ⟨b, by simpa [e] using h⟩
    obtain ⟨v,hv⟩ := choose
    have ne : v ≠ o := by
      intro eq
      subst v
      simp [oddBox, pair, empty] at hv
    rw [move] at hv
    obtain ⟨vs,idx,valid,ok⟩ := ih _ hv
    refine ⟨(i,o,v) :: vs, by simp [idx], ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with e|e
      · subst r
        exact ⟨rfl,ne⟩
      · exact valid r e
    · rw [move]
      exact ok

#print axioms origin
end OriginLineParity
