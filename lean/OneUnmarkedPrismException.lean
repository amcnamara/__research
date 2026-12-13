import Std

/-! Inward bounds from the common small and large terminal responses.
    The exceptional vertex is used once even for a triangle of contacts. -/
namespace OneUnmarkedPrismException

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

def probability (shared : Bool) (x y z : Nat) : Nat × Nat :=
  let n := s*(s+z)
  (n,n + s*(x+y) + if shared then 0 else y*z)

def certified (shared : Bool) : Bool :=
  let x := if shared then node 3 1 1 (arm 9) odd else node 2 2 1 (arm 9) odd
  let y := if shared then x else even
  let z := node (if shared then 7 else 6) 0 1 even terminals
  let lo := probability shared x.2 y.2 z.1
  let hi := probability shared x.1 y.1 z.2
  decide (0 < lo.2 ∧ 0 < hi.2 ∧ 20000 * 2^20 * (hi.1*lo.2-lo.1*hi.2) >
    (10000 * 2^20 + 40000 + 2 * 2^20) * lo.2 * hi.2)

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

theorem mixed_seven : certified false = true := by decide +kernel
theorem shared_nine : certified true = true := by decide +kernel

#print axioms mixed_seven
#print axioms shared_nine
end OneUnmarkedPrismException
