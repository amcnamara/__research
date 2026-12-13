import Std.Tactic

/-! All density caps below are in millionths. Each row lists an initial
cap and one certified upper bound per surviving scalar conditioning.
The step conditions are those of QuarterEnvelope.propagate. -/

namespace DescendingSupportPotential

theorem lowerChild {x y s t n q K : Nat} (hn : 0 < n)
    (minimal : x*s ≤ y*n) (parent : y*q ≤ n*K)
    (survival : t*n ≤ s*q) : t*x ≤ n*K := by
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n*(t*x) = x*(t*n) := by ac_rfl
    _ ≤ x*(s*q) := Nat.mul_le_mul_left x survival
    _ = x*s*q := (Nat.mul_assoc _ _ _).symm
    _ ≤ y*n*q := Nat.mul_le_mul_right _ minimal
    _ = n*(y*q) := by ac_rfl
    _ ≤ n*(n*K) := Nat.mul_le_mul_left _ parent

def cap (j : Nat) := max 1 (j-9)

def enough (j : Nat) : Bool :=
  decide ((2^(cap j-1)-1)*65^(j-1)*1600 < 7*126^(j-1) ∧ cap j+1 ≤ j)

def steps : List Nat → Bool
  | [] => false
  | [_] => true
  | u :: v :: vs =>
    decide (u ≤ 1000000 ∧ u ≤ v ∧
      256*(u*(1000000-u)) ≤ 15625*((v-u)*(v-u)) ∧
      256*u ≤ 31250*(v-u)) && steps (v::vs)

def initial (den cut root loss : Nat) (row : List Nat) : Bool :=
  let a := row.headD 0
  decide (row.length = 20 ∧ den < cut ∧ cut + root < 495000 ∧
    1000000*den*(1000000-den) ≤ a*649*(cut-den)^2 ∧
    root^2*128^19 ≤ loss*(495000-cut-root)*649*63^19 ∧
    10*a+3*loss ≤ 272000 ∧ row.getLastD 0 + loss < 980000)
  && steps row && enough 20

def transition (j prior next : Nat) : Bool :=
  let r := cap j
  decide (prior*128*2^r ≤ next*63*(2^(r+1)-1))

def follow (j prior : Nat) : List (List Nat) → Bool
  | [] => decide (j = 2 ∧ 64*634450 < 63*1000000) &&
    transition 2 prior 634450
  | row :: rows =>
    let a := row.headD 0
    let last := row.getLastD 0
    decide (2 < j ∧ row.length = j-1 ∧
      3*last*128^(21-j) + 10*a*63^(21-j) < 3*980000*128^(21-j)) &&
      transition j prior a && steps row && enough (j-1) && follow (j-1) a rows

theorem firstCases :
    initial 250000 400000 2000 46866
      [12841, 27253, 48094, 75482, 109296, 149234, 194843, 245542, 300635, 359328, 420743, 483934, 547901, 611607, 673993, 733993, 790553, 842638, 889249, 929419] = true ∧
    initial 360000 480000 100 732
      [24654, 44503, 70898, 103750, 142782, 187563, 237530, 292003, 350203, 411264, 474249, 538165, 601979, 664634, 725066, 782216, 835047, 882553, 923763, 957732] = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem allDescents : follow 20 27200
 [[27639, 48623, 76154, 110106, 150173, 195900, 246703, 301883, 360645, 422110, 485329, 549302, 612991, 675336, 735272, 791745, 843721, 890201, 930219],
  [28092, 49243, 76939, 111051, 151268, 197132, 248055, 303337, 362179, 423700, 486951, 550930, 614598, 676895, 736756, 793127, 844976, 891303],
  [28566, 49889, 77757, 112034, 152407, 198413, 249461, 304847, 363771, 425350, 488633, 552617, 616262, 678508, 738291, 794556, 846272],
  [29077, 50584, 78635, 113089, 153627, 199783, 250963, 306460, 365471, 427111, 490428, 554417, 618037, 680229, 739927, 796078],
  [29655, 51369, 79625, 114277, 155000, 201324, 252651, 308272, 367380, 429088, 492442, 556435, 620027, 682156, 741758],
  [30363, 52326, 80830, 115720, 156666, 203193, 254697, 310466, 369690, 431479, 494876, 558873, 622428, 684480],
  [31335, 53636, 82475, 117687, 158934, 205733, 257476, 313444, 372823, 434719, 498172, 562172, 625676],
  [32860, 55679, 85030, 120733, 162438, 209652, 261756, 318024, 377635, 439689, 503222, 567221],
  [35608, 59328, 89567, 126119, 168613, 216538, 269260, 326038, 386040, 448356, 512014],
  [41341, 66823, 98787, 136980, 180990, 230272, 284161, 341891, 402607, 465382],
  [55997, 85427, 121206, 162981, 210258, 262417, 318731, 378378, 440456],
  [75848, 109737, 149745, 195419, 246174, 301314, 360045, 421487],
  [102736, 141599, 186225, 236054, 290410, 348516, 409509],
  [139156, 183458, 233000, 287112, 345022, 405871],
  [188487, 238548, 293102, 351366, 412473],
  [255306, 311119, 370377, 432189],
  [345812, 406693, 469569],
  [468402, 532275]] = true := by decide

#print axioms lowerChild
#print axioms firstCases
#print axioms allDescents
end DescendingSupportPotential
