import Std

/- Linear trace over { (s,t) | st = Q(z) }. This is a sum in F₂,
   including when the fiber has three elements. -/
namespace QuadraticRepairTrace

abbrev Cube (ι : Type) := ι → Bool
abbrev P (ι : Type) := Cube ι → Bool
abbrev Row (ι : Type) := Bool → Bool → P ι

variable {ι : Type}

inductive Degree : Nat → P ι → Prop
  | const (d : Nat) (b : Bool) : Degree d (fun _ => b)
  | coord (i : ι) : Degree 1 (fun x => x i)
  | add {d : Nat} {a b : P ι} : Degree d a → Degree d b →
      Degree d (fun x => xor (a x) (b x))
  | mul {i j : Nat} {a b : P ι} : Degree i a → Degree j b →
      Degree (i+j) (fun x => a x && b x)
  | up {d : Nat} {a : P ι} : Degree d a → Degree (d+1) a

/-- Group monomials by which of the two private variables occur. -/
inductive PairDegree : Nat → Row ι → Prop
  | old {d : Nat} {f : P ι} : Degree d f → PairDegree d (fun _ _ => f)
  | left {d : Nat} {f : P ι} : Degree d f →
      PairDegree (d+1) (fun s _ x => f x && s)
  | right {d : Nat} {f : P ι} : Degree d f →
      PairDegree (d+1) (fun _ t x => f x && t)
  | both {d : Nat} {f : P ι} : Degree d f →
      PairDegree (d+2) (fun s t x => f x && (s && t))
  | add {d : Nat} {a b : Row ι} : PairDegree d a → PairDegree d b →
      PairDegree d (fun s t x => xor (a s t x) (b s t x))

def push (q : P ι) (f : Row ι) (x : Cube ι) : Bool :=
  if q x then f true true x else
    xor (xor (f false false x) (f true false x)) (f false true x)

theorem fixed (q f : P ι) : push q (fun _ _ => f) = f := by
  funext x
  dsimp only [push]
  cases q x <;> cases f x <;> rfl

theorem kill (q : P ι) (f : Row ι) (x : Cube ι) :
    push q (fun s t z => f s t z && xor (s && t) (q z)) x = false := by
  dsimp only [push]
  cases q x <;> simp

theorem factor (q r : P ι) (f : Row ι) (x : Cube ι) :
    push q (fun s t z => f s t z && r z) x = (push q f x && r x) := by
  dsimp only [push]
  cases q x <;> cases r x <;> simp

private theorem plus (q : P ι) (a b : Row ι) :
    push q (fun s t z => xor (a s t z) (b s t z)) =
      (fun x => xor (push q a x) (push q b x)) := by
  funext x
  dsimp only [push]
  cases q x
  · exact (by decide : ∀ a b c d e f : Bool,
       xor (xor (xor a b) (xor c d)) (xor e f) =
       xor (xor (xor a c) e) (xor (xor b d) f)) _ _ _ _ _ _
  · rfl

theorem degree_preserved {q : P ι} (hq : Degree 2 q)
    {d : Nat} {f : Row ι} (hf : PairDegree d f) :
    Degree d (push q f) := by
  induction hf with
  | old h => rw [fixed]; exact h
  | @left _ a h =>
    have e : push q (fun s _ x => a x && s) = a := by
      funext x
      dsimp only [push]
      cases q x <;> cases a x <;> rfl
    rw [e]
    exact .up h
  | @right _ a h =>
    have e : push q (fun _ t x => a x && t) = a := by
      funext x
      dsimp only [push]
      cases q x <;> cases a x <;> rfl
    rw [e]
    exact .up h
  | @both _ a h =>
    have e : push q (fun s t x => a x && (s && t)) = (fun x => a x && q x) := by
      funext x
      dsimp only [push]
      cases q x <;> cases a x <;> rfl
    rw [e]
    exact .mul h hq
  | add _ _ a b => rw [plus]; exact .add a b

#print axioms fixed
#print axioms kill
#print axioms factor
#print axioms degree_preserved
end QuadraticRepairTrace
