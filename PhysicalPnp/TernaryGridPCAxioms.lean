import PhysicalPnp.TernaryGridPC

/-! Local polynomial-calculus derivations for the additive three-color
coordinates. A unit indicator at colors 0, 1, 2 gives the coordinate
0, 1, −1 respectively. All identities are over the field of three elements. -/
namespace PhysicalPnp.TernaryGridPC

open MvPolynomial

noncomputable section

abbrev Indicators (V : Type*) := Poly (V × Fin 3)

def indicator (v : V) (i : Fin 3) : Indicators V := X (v, i)

def oneColor (v : V) : Indicators V :=
  indicator v 0 + indicator v 1 + indicator v 2 - 1

inductive IndicatorAxiom (es : List (V × V)) : Indicators V → Prop
  | boolean (v : V) (i : Fin 3) :
      IndicatorAxiom es ((indicator v i)^2 - indicator v i)
  | one (v : V) : IndicatorAxiom es (oneColor v)
  | distinct (v : V) (i j : Fin 3) (different : i ≠ j) :
      IndicatorAxiom es (indicator v i * indicator v j)
  | edge {u v : V} (here : (u, v) ∈ es) (i : Fin 3) :
      IndicatorAxiom es (indicator u i * indicator v i)

inductive GridAxiom (es : List (V × V)) : Poly V → Prop
  | field (v : V) : GridAxiom es (X v ^ 3 - X v)
  | edge {u v : V} (here : (u, v) ∈ es) : GridAxiom es ((X u - X v)^2 - 1)

def coordinate (v : V) : Indicators V := indicator v 1 - indicator v 2

theorem coordinate_degree (v : V) : (coordinate v).totalDegree ≤ 1 :=
  (totalDegree_sub ..).trans (by simp [indicator])

private theorem one_degree (v : V) : (oneColor v).totalDegree ≤ 1 := by
  apply (totalDegree_sub ..).trans
  apply max_le _ (by simp)
  apply (totalDegree_add ..).trans
  apply max_le _ (by simp [indicator])
  exact (totalDegree_add ..).trans (by simp [indicator])

namespace IndicatorAxiom

variable {es : List (V × V)}

private theorem bool_line (v : V) (i : Fin 3) :
    Derives (IndicatorAxiom es) 2 ((indicator v i)^2 - indicator v i) :=
  .initial (.boolean v i) ((totalDegree_sub ..).trans (by simp [indicator]))

private theorem norm_line (v : V) : Derives (IndicatorAxiom es) 1 (oneColor v) :=
  .initial (.one v) (one_degree v)

private theorem excl_line (v : V) : Derives (IndicatorAxiom es) 2
    (indicator v 1 * indicator v 2) :=
  .initial (.distinct v 1 2 (by decide)) ((totalDegree_mul ..).trans (by simp [indicator]))

private theorem edge_line {u v : V} (here : (u, v) ∈ es) (i : Fin 3) :
    Derives (IndicatorAxiom es) 2 (indicator u i * indicator v i) :=
  .initial (.edge here i) ((totalDegree_mul ..).trans (by simp [indicator]))

private theorem times_indicator (v : V) (i : Fin 3) {p : Indicators V}
    (line : Derives (IndicatorAxiom es) d p) :
    Derives (IndicatorAxiom es) (d+1) (indicator v i * p) := by
  apply Derives.variableMul (v,i) (line.weaken (by omega))
  exact (totalDegree_mul ..).trans (by simpa [Nat.add_comm] using Nat.add_le_add_left line.degree 1)

private theorem cube_line (v : V) (i : Fin 3) :
    Derives (IndicatorAxiom es) 3 ((indicator v i)^3 - indicator v i) := by
  have b := bool_line (es := es) v i
  convert (times_indicator v i b).add (b.weaken (by decide)) using 1
  ring

private theorem three_zero : (3 : Indicators V) = 0 := by
  have h : (3 : Scalar) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (C : Scalar →+* Indicators V) h

theorem field_line (es : List (V × V)) (v : V) :
    Derives (IndicatorAxiom es) 3 ((coordinate v)^3 - coordinate v) := by
  have identity (a b : Indicators V) :
      (a-b)^3 - (a-b) = (a^3-a) - (b^3-b) + 3*(a*b^2-a^2*b) := by ring
  rw [coordinate, identity, three_zero, zero_mul, add_zero]
  exact (cube_line v 1).sub (cube_line v 2)

private theorem product_line {u v : V} (here : (u,v) ∈ es) :
    Derives (IndicatorAxiom es) 2
      ((1-indicator u 1-indicator u 2) * (1-indicator v 1-indicator v 2)) := by
  have a := norm_line (es := es) u
  have z := norm_line (es := es) v
  have h := ((((edge_line here 0).sub (times_indicator u 0 z)).sub
    (a.weaken (by decide))).add (times_indicator v 1 a)).add (times_indicator v 2 a)
  convert h using 1
  unfold oneColor
  ring

theorem edge_line_coordinate (es : List (V × V)) {u v : V} (here : (u,v) ∈ es) :
    Derives (IndicatorAxiom es) 2 ((coordinate u - coordinate v)^2 - 1) := by
  let a := indicator u 1
  let b := indicator u 2
  let c := indicator v 1
  let d := indicator v 2
  have identity :
      ((a-b)-(c-d))^2-1 =
        (((a^2-a + (b^2-b) + (c^2-c) + (d^2-d)) - (a*b+c*d)) - (a*b+c*d))
          - (a*c+b*d) - ((1-a-b)*(1-c-d)) + 3*(a*d+b*c) := by ring
  change Derives _ 2 (((a-b)-(c-d))^2-1)
  rw [identity, three_zero, zero_mul, add_zero]
  have diagonals := (excl_line (es := es) u).add (excl_line v)
  have bools := (((bool_line (es := es) u 1).add (bool_line u 2)).add
    (bool_line v 1)).add (bool_line v 2)
  exact ((((bools.sub diagonals).sub diagonals).sub
    ((edge_line here 1).add (edge_line here 2))).sub (product_line here))

end IndicatorAxiom

end

end PhysicalPnp.TernaryGridPC
