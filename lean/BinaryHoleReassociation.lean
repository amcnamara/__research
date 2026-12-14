import Init

/- P can be coefficient lists with convolution as multiplication.
   The degree predicates concern only the coefficient variables.
   Multiplication of a derivation using scale is legal only when both
   current endpoints are quadratic and the multiplier is linear. -/
namespace BinaryHoleReassociation

variable {P : Type} [Mul P]

inductive Small (linear : P → Prop) : P → Prop
  | atom {x} : linear x → Small linear x
  | pair {x y} : linear x → linear y → Small linear (x * y)

inductive Trace (linear : P → Prop) (base : P → P → Prop) : P → P → Prop
  | input {x y} : base x y → Trace linear base x y
  | sym {x y} : Trace linear base x y → Trace linear base y x
  | chain {x y z} : Trace linear base x y → Trace linear base y z → Trace linear base x z
  | scale {x y w} : Trace linear base x y →
      Small linear x → Small linear y → linear w → Trace linear base (x * w) (y * w)

variable {lin : P → Prop} {E : P → P → Prop}
variable {x y u v l r a b c : P}

theorem rectangle
    (assoc : ∀ p q s : P, (p * q) * s = p * (q * s))
    (comm : ∀ p q : P, p * q = q * p)
    (hx : lin x) (hy : lin y) (hu : lin u) (hv : lin v)
    (hl : lin l) (hr : lin r) (ha : lin a) (hb : lin b)
    (left : Trace lin E l (x * y)) (right : Trace lin E r (u * v))
    (top : Trace lin E a (x * u)) (bottom : Trace lin E b (y * v))
    (final : Trace lin E c (l * r)) : Trace lin E c (a * b) := by
  have first := right.scale (.atom hr) (.pair hu hv) hy
  have second := bottom.scale (.atom hb) (.pair hy hv) hu
  rw [comm u v, assoc v u y, comm u y, ← assoc v y u, comm v y] at first
  have drop : Trace lin E (r * y) (b * u) := first.chain second.sym
  have middle := drop.scale (.pair hr hy) (.pair hb hu) hx
  rw [assoc r y x, comm y x, comm r (x * y), assoc b u x,
      comm u x, comm b (x * u)] at middle
  exact final.chain ((left.scale (.atom hl) (.pair hx hy) hr).chain
    (middle.chain (top.scale (.atom ha) (.pair hx hu) hb).sym))

#print axioms rectangle

end BinaryHoleReassociation
