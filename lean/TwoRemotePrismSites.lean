import Mathlib.Tactic

namespace TwoRemotePrismSites

def num (d a c : ℝ) := d * (1+a+(a+c)*d)
def den (d a c : ℝ) := 1+2*a*d+c*d^2

/-- Common switch neighbors are charged once in c, even though both
    hubs are occupied. Monotonicity is needed across all overlaps. -/
theorem odds_mono {d a c D A C : ℝ}
    (d0 : 0 ≤ d) (a0 : 0 ≤ a) (c0 : 0 ≤ c)
    (hd : d ≤ D) (ha : a ≤ A) (hc : c ≤ C)
    (D1 : D ≤ 1) (C1 : C ≤ 1) :
    num d a c / den d a c ≤ num D A C / den D A C := by
  have D0 := d0.trans hd
  have A0 := a0.trans ha
  have C0 := c0.trans hc
  have h : 0 ≤ 1-c*d*D := sub_nonneg.mpr (calc
    c*d*D ≤ 1*1*1 := by gcongr <;> linarith only [hd, D1, hc, C1]
    _ = 1 := by norm_num)
  have k : 0 ≤ 1-c*D^2 := sub_nonneg.mpr (calc
    c*D^2 ≤ 1*1^2 := by gcongr; linarith only [D1, hc, C1]
    _ = 1 := by norm_num)
  have one := sub_nonneg.mpr D1
  have d' := sub_nonneg.mpr hd
  have a' := sub_nonneg.mpr ha
  have c' := sub_nonneg.mpr hc
  calc
    _ ≤ num D a c / den D a c := by
      apply (div_le_div_iff₀ (by unfold den; positivity) (by unfold den; positivity)).2
      rw [← sub_nonneg]
      have pos : 0 ≤ (D-d)*((1+a)*(1-c*d*D)+(a+c)*(D+d+2*a*d*D)) := by positivity
      convert pos using 1
      unfold den num
      ring
    _ ≤ num D A c / den D A c := by
      apply (div_le_div_iff₀ (by unfold den; positivity) (by unfold den; positivity)).2
      rw [← sub_nonneg]
      have pos : 0 ≤ (A-a)*D*(1-D)*(1-c*D^2) := by positivity
      convert pos using 1
      unfold den num
      ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by unfold den; positivity) (by unfold den; positivity)).2
      rw [← sub_nonneg]
      have pos : 0 ≤ (C-c)*D^2*(1-D)*(1+A*D) := by positivity
      convert pos using 1
      unfold den num
      ring

-- Same inward grid convention as OneUnmarkedPrismException.
def s : Nat := 10^24
abbrev Bounds := Nat × Nat
def terminals : Bounds := (65*s/1000, 73*s/100)

def node (j k d : Nat) (x y : Bounds) : Bounds :=
  let n := s^(1+j+k)
  let large := d*(s+x.2)^j*(s+y.2)^k
  let small := d*(s+x.1)^j*(s+y.1)^k
  ((n+large-1)/large,n/small)

def half (j : Nat) (x : Bounds) := node j 0 2 x x
def odd := half 32 (half 32 (half 32 (half 32 (half 14 terminals))))
def even := half 32 odd

def arm : Nat → Bounds
  | 0 => terminals
  | i+1 => node 3 2 1 (arm i) (if i%2=0 then even else odd)

-- d=p/q, a=r/t and c=u/v. Multiply numerator and denominator by q²tv.
def mass (x y m : Nat) : Nat × Nat :=
  let p := s^5
  let q := (s+x)^5
  let r := s^12
  let t := (s+y)^12
  let u := s^m
  let v := (s+y)^m
  let b := q^2*t*v + 2*p*r*q*v + p^2*u*t
  let n := p*q*(t+r)*v + p^2*(r*v+u*t)
  (b,b+2*n)

def certified : Bool :=
  let x := node 3 1 1 (arm 8) even
  let lo := mass x.1 odd.1 24
  let hi := mass x.2 odd.2 12
  decide (0 < lo.2 ∧ 0 < hi.2 ∧ 20000 * 2^20 * (hi.1*lo.2-lo.1*hi.2) >
    (10000 * 2^20 + 40000 + 2 * 2^20) * lo.2 * hi.2)

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

theorem twelve_switches : certified = true := by decide +kernel

#print axioms odds_mono
#print axioms twelve_switches
end TwoRemotePrismSites
