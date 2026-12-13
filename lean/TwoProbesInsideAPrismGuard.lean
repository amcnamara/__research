/- A unit-closed partial assignment on a nine-position tripartite cell.
   F i b means that position i has been assigned b. Positions 0..2 are
   group A, 3..5 are B and 6..8 are C. Assignments may be incomplete. -/
namespace TwoProbesInsideAPrismGuard

def bad (i j k : Nat) : Bool := (i + j + k) % 3 != 0

structure Closed (F : Nat → Bool → Prop) (h : Bool) : Prop where
  disjoint : ∀ i, F i false → F i true → False
  bin0 : ∀ i : Nat, i = 0 ∨ i = 3 ∨ i = 6 → F (i+1) h → F i (!h)
  bin1 : ∀ i : Nat, i = 0 ∨ i = 3 ∨ i = 6 → F i h → F (i+1) (!h)
  toA : ∀ i j k, i < 3 ∧ j < 3 ∧ k < 3 →
    F (3+j) (bad i j k) → F (6+k) (bad i j k) → F i (!(bad i j k))
  toB : ∀ i j k, i < 3 ∧ j < 3 ∧ k < 3 →
    F i (bad i j k) → F (6+k) (bad i j k) → F (3+j) (!(bad i j k))
  toC : ∀ i j k, i < 3 ∧ j < 3 ∧ k < 3 →
    F i (bad i j k) → F (3+j) (bad i j k) → F (6+k) (!(bad i j k))

/-- Once the three forbidden pairs have been exposed with a common sign,
    fixing A₀ and B₀ cannot leave a consistent unit-closed partial word. -/
theorem twoProbes (F : Nat → Bool → Prop) (h a b : Bool)
    (R : Closed F h) (ha : F 0 a) (hb : F 3 b) : False := by
  cases h <;> cases a <;> cases b
  · have pb11 := R.bin1 3 (by decide) hb
    have pa11 := R.bin1 0 (by decide) ha
    have pc01 := R.toC 0 0 0 (by decide) ha hb
    exact R.disjoint 1 (R.toA 1 1 0 (by decide) pb11 pc01) pa11
  · have pa11 := R.bin1 0 (by decide) ha
    have pc00 := R.toC 1 0 0 (by decide) pa11 hb
    have pc11 := R.bin1 6 (by decide) pc00
    exact R.disjoint 1 (R.toA 1 0 1 (by decide) hb pc11) pa11
  · have pb11 := R.bin1 3 (by decide) hb
    have pc00 := R.toC 0 1 0 (by decide) ha pb11
    have pc11 := R.bin1 6 (by decide) pc00
    exact R.disjoint 0 (R.toA 0 1 1 (by decide) pb11 pc11) ha
  · have pc10 := R.toC 0 0 1 (by decide) ha hb
    have pc01 := R.bin0 6 (by decide) pc10
    have pc20 := R.toC 0 0 2 (by decide) ha hb
    have pb10 := R.toB 0 1 0 (by decide) ha pc01
    have pb20 := R.toB 0 2 0 (by decide) ha pc01
    have pa10 := R.toA 1 0 0 (by decide) hb pc01
    exact R.disjoint 1 pa10 (R.toA 1 1 1 (by decide) pb10 pc10)
  · have pc01 := R.toC 0 0 0 (by decide) ha hb
    have pc10 := R.bin1 6 (by decide) pc01
    have pb21 := R.toB 0 2 1 (by decide) ha pc10
    have pa21 := R.toA 2 0 1 (by decide) hb pc10
    exact R.disjoint 2 (R.toA 2 2 0 (by decide) pb21 pc01) pa21
  · have pb10 := R.bin1 3 (by decide) hb
    have pc21 := R.toC 0 1 2 (by decide) ha pb10
    have pa20 := R.toA 2 0 2 (by decide) hb pc21
    have pc01 := R.toC 2 1 0 (by decide) pa20 pb10
    have pc10 := R.bin1 6 (by decide) pc01
    have pb21 := R.toB 0 2 1 (by decide) ha pc10
    have pa10 := R.toA 1 0 0 (by decide) hb pc01
    exact R.disjoint 1 pa10 (R.toA 1 1 1 (by decide) pb10 pc10)
  · have pa10 := R.bin1 0 (by decide) ha
    have pc21 := R.toC 1 0 2 (by decide) pa10 hb
    have pb20 := R.toB 0 2 2 (by decide) ha pc21
    have pc01 := R.toC 1 2 0 (by decide) pa10 pb20
    have pc10 := R.bin1 6 (by decide) pc01
    have pb10 := R.toB 0 1 0 (by decide) ha pc01
    exact R.disjoint 1 pa10 (R.toA 1 1 1 (by decide) pb10 pc10)
  · have pb10 := R.bin1 3 (by decide) hb
    have pa10 := R.bin1 0 (by decide) ha
    have pc10 := R.toC 0 0 1 (by decide) ha hb
    have pc20 := R.toC 0 0 2 (by decide) ha hb
    exact R.disjoint 1 pa10 (R.toA 1 1 1 (by decide) pb10 pc10)

#print axioms twoProbes
end TwoProbesInsideAPrismGuard
