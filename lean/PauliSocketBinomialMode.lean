import Mathlib.Tactic

/-! The cost of conditioning a signed group on its specified number of false sockets. -/
namespace PauliSocket

/-- Probability numerator for j false sockets under Bernoulli k/n. -/
def groupMass (n k j : Nat) := n.choose j*k^j*(n-k)^(n-j)

private theorem adjacent (n k i : Nat) (hi : i<n) :
    let term := k^i*(n-k)^(n-(i+1))
    groupMass n k i = n.choose i*(n-k)*term ∧
    groupMass n k (i+1) = n.choose (i+1)*k*term := by
  dsimp [groupMass]
  rw [show n-i=(n-(i+1))+1 by omega,pow_succ,pow_succ]
  constructor <;> ring

private theorem steps (n k i : Nat) (hk : k≤n) (hi : i<n) :
    (i < k → groupMass n k i ≤ groupMass n k (i+1)) ∧
    (k ≤ i → groupMass n k (i+1) ≤ groupMass n k i) := by
  have old : n.choose i*(n-k)*(i+1) = n.choose i*((i+1)*(n-k)) := by ring
  have new : n.choose (i+1)*k*(i+1) = n.choose i*(k*(n-i)) := by
    calc
      _ = (n.choose (i+1)*(i+1))*k := by ring
      _ = _ := by rw [Nat.choose_succ_right_eq]; ring
  have kdiff : n-k+k=n := Nat.sub_add_cancel hk
  have idiff : n-i+i=n := Nat.sub_add_cancel hi.le
  obtain ⟨prev,next⟩ := adjacent n k i hi
  rw [prev,next]
  constructor
  · intro h
    apply Nat.mul_le_mul_right
    apply (fun h' => Nat.le_of_mul_le_mul_right h' (Nat.succ_pos i))
    rw [old,new]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul (by omega) (by omega)
  · intro h
    apply Nat.mul_le_mul_right
    apply (fun h' => Nat.le_of_mul_le_mul_right h' (Nat.succ_pos i))
    rw [old,new]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

theorem group_mode (n k i : Nat) (hk : k≤n) (hi : i≤n) :
    groupMass n k i ≤ groupMass n k k := by
  rcases le_total i k with h|h
  · exact Nat.decreasingInduction (motive:=fun j _ => groupMass n k j≤groupMass n k k)
      (fun j hj ih => ((steps n k j hk (lt_of_lt_of_le hj hk)).1 hj).trans ih) le_rfl h
  · exact Nat.le_induction (m:=k) (P:=fun j _ => j≤n → groupMass n k j≤groupMass n k k)
      (fun _ => le_rfl) (fun j hj ih h1 =>
        ((steps n k j hk (by omega)).2 hj).trans (ih (by omega))) i h hi

/-- For n>0, division by n^n gives probability at least 1/(n+1). The formula also covers
the degenerate groups at k=0 and k=n, with the usual value 0^0=1. -/
theorem signed_mode_cost (n k : Nat) (hk : k≤n) : n^n ≤ (n+1)*groupMass n k k := by
  have total : (∑ i ∈ Finset.range (n+1), groupMass n k i) = n^n := by
    calc
      _ = (k+(n-k))^n := by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro i _
        simp only [groupMass,Nat.cast_id]
        ring
      _ = _ := by rw [Nat.add_sub_of_le hk]
  rw [←total]
  simpa using Finset.sum_le_card_nsmul (Finset.range (n+1)) (groupMass n k) (groupMass n k k)
    (fun i hi => group_mode n k i hk (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

#print axioms PauliSocket.signed_mode_cost
end PauliSocket
