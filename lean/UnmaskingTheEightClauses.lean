import Std

/-!
The eight actual majority and not-all-equal violations on masked inputs
generate exactly an ordinary violation and an unmasked OR definition
through degree three over the binary field.
-/

namespace UnmaskingTheEightClauses
abbrev B := Fin 2
abbrev Row := B → B → B → B → B → B
def add (f g : Row) : Row := fun a b c r w => f a b c r w + g a b c r w
def mul (f g : Row) : Row := fun a b c r w => f a b c r w * g a b c r w

-- The last two coordinates are the mask and the unmasked output.
def gate (i : Fin 4) (s : B) : Row := fun a b c r w =>
  let u := a+r
  let v := b+r
  let z := w+r
  let e := 1+r
  match i.val with
  | 0 => (1+u+s)*(1+v+s)*(z+s)
  | 1 => (1+u+s)*(1+e+s)*(z+s)
  | 2 => (1+v+s)*(1+e+s)*(z+s)
  | _ => (z+s)*(c+r+s)*(r+s)

def pair (i : Fin 4) : Row := fun a b c _ w =>
  match i.val with
  | 0 => (a+w)*(b+w)
  | 1 => a*(1+w)
  | 2 => b*(1+w)
  | _ => (1+w)*(1+c)

def join (i : Fin 4) (s : B) : Row := fun _ _ _ r w =>
  if i.val = 3 then r+s else w+r+s

def factor (j : Fin 3) : Row := fun a b c _ _ =>
  match j.val with
  | 0 => a
  | 1 => b
  | _ => 1+c

def out : Row := fun a b _ _ w => w+a+b+a*b
def old : Row := fun a b c _ _ => (1+a)*(1+b)*(1+c)

-- The only multiplication rules have a named quadratic parent and
-- an affine factor. Addition is unrestricted.
structure Closed (P : Row → Prop) : Prop where
  sum : ∀ {f g}, P f → P g → P (add f g)
  left : ∀ (i : Fin 4) (s : B), P (pair i) → P (mul (pair i) (join i s))
  right : ∀ (j : Fin 3), P out → P (mul out (factor j))

set_option maxHeartbeats 2500000

theorem merge (i : Fin 4) : pair i = add (gate i 0) (gate i 1) := by
  funext a b c r w
  revert i a b c r w
  decide +kernel

theorem separate (i : Fin 4) (s : B) : gate i s = mul (pair i) (join i s) := by
  funext a b c r w
  revert i s a b c r w
  decide +kernel

theorem eliminate {P : Row → Prop} (h : Closed P) :
    (∀ i s, P (gate i s)) ↔ P out ∧ P old := by
  have e : out = add (add (pair 0) (pair 1)) (pair 2) := by
    funext a b c r w
    revert a b c r w
    decide +kernel
  constructor
  · intro hp
    have p (i) : P (pair i) := by
      rw [merge]
      exact h.sum (hp i 0) (hp i 1)
    have z : P out := by rw [e]; exact h.sum (h.sum (p 0) (p 1)) (p 2)
    refine ⟨z, ?_⟩
    have v : old = add (pair 3) (mul out (factor 2)) := by
      funext a b c r w
      revert a b c r w
      decide +kernel
    rw [v]
    exact h.sum (p 3) (h.right 2 z)
  · rintro ⟨z,o⟩ i s
    have x : pair 1 = mul out (factor 0) := by
      funext a b c r w
      revert a b c r w
      decide +kernel
    have y : pair 2 = mul out (factor 1) := by
      funext a b c r w
      revert a b c r w
      decide +kernel
    have r : pair 0 = add (add out (pair 1)) (pair 2) := by
      funext a b c r w
      revert a b c r w
      decide +kernel
    have t : pair 3 = add old (mul out (factor 2)) := by
      funext a b c r w
      revert a b c r w
      decide +kernel
    have hx : P (pair 1) := by rw [x]; exact h.right 0 z
    have hy : P (pair 2) := by rw [y]; exact h.right 1 z
    rw [separate]
    apply h.left
    have p : P (pair 0) := by rw [r]; exact h.sum (h.sum z hx) hy
    have v : P (pair 3) := by rw [t]; exact h.sum o (h.right 2 z)
    match i with
    | ⟨0, _⟩ => exact p
    | ⟨1, _⟩ => exact hx
    | ⟨2, _⟩ => exact hy
    | ⟨3, _⟩ => exact v

#print axioms eliminate
end UnmaskingTheEightClauses
