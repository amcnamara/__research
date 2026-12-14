import Std

namespace BalancedPhysicalPlacements

def weight (q r : Nat) : Nat :=
  if r=0 ∨ r=q then 2 else if q=3 then 3 else if r=1 ∨ r=4 then 5 else 10

def words : Nat → List Nat
  | 0 => [0]
  | n+1 => words n ++ (words n).map (·+1)

def atResidue (q r : Nat) : Nat :=
  ((words q).filter (fun k => k%q == r)).length

theorem actual :
    (∀ r : Fin 3, atResidue 3 r.val = weight 3 r.val) ∧
    (∀ r : Fin 5, atResidue 5 r.val = weight 5 r.val) := by decide

theorem links :
    (∀ k : Fin 4, weight 3 k.val * (6 / weight 3 k.val) = 6) ∧
    (∀ k : Fin 6, weight 5 k.val * (10 / weight 5 k.val) = 10) := by decide

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def choose (n k : Nat) := fact n / (fact k * fact (n-k))
def perm (n k : Nat) := fact n / fact (n-k)

theorem sites : ∀ z : Fin 14,
    choose 133 (60+z.val) * perm (60+z.val) 60 * perm (73-z.val) 60 *
      (25740 / choose 13 z.val) = perm 133 120 * 25740 := by
  set_option maxRecDepth 4096 in
    decide

/-- The unrank interval consists of suffix paths times the independent
choice digits at the current prefix. -/
theorem interval (r n k : Nat) (h : r < n*k) :
    r / k < n ∧ r % k < k ∧ r = k*(r/k)+r%k := by
  have p : 0 < k := by
    cases k with
    | zero => simp at h
    | succ k => omega
  exact ⟨(Nat.div_lt_iff_lt_mul p).mpr h,Nat.mod_lt _ p, (Nat.div_add_mod r k).symm⟩

/-- New local gate deciding whether a little-endian free digit is below
its permitted threshold. One bit above the previous comparison. -/
theorem compareBit (u v a b K : Nat) (h : u < K) (g : v < K)
    (i : a ≤ 1) (j : b ≤ 1) :
    (a*K + u < b*K + v) ↔ (if b = 0 then a=0 ∧ u<v else a=0 ∨ u<v) := by
  have av : a=0 ∨ a=1 := by omega
  have bv : b=0 ∨ b=1 := by omega
  rcases av with rfl | rfl <;> rcases bv with rfl | rfl <;> simp <;> omega

#print axioms actual
#print axioms links
#print axioms sites
#print axioms interval
#print axioms compareBit
end BalancedPhysicalPlacements
