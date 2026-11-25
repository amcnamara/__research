import PhysicalPnp.FoldedPulseFirstPassage

/-! A matching-order upper bound for the fair local search. Cut the
periodic grid at any true peak. Reaching either end of the cut interval
always suffices, regardless of what the other samples say. -/
namespace PhysicalPnp.FoldedSAT.Pulse.Waiting

open IntervalWalkClock
open RobustWitness (Formula)

private def position (J a k : ℕ) := (a+k)%J

private theorem advance (J a k : ℕ) (pos : 0<J) :
    rightSite J (position J a k)=position J a (k+1) := by
  unfold position rightSite
  rw [←Nat.add_assoc]
  conv_rhs => rw [←Nat.mod_add_mod (a+k) J 1]
  have inside := Nat.mod_lt (a+k) pos
  split
  · rename_i small; exact (Nat.mod_eq_of_lt small).symm
  · rename_i full
    have eq : (a+k)%J+1=J := by omega
    rw [eq,Nat.mod_self]

private theorem retreat (J a k : ℕ) (pos : 0<J) (away : 0<k) :
    leftSite J (position J a k)=position J a (k-1) := by
  have inverse {i : ℕ} (hi : i<J) : leftSite J (rightSite J i)=i := by
    unfold leftSite rightSite
    split <;> split <;> omega
  have adjacent := advance J a (k-1) pos
  rw [show k-1+1=k by omega] at adjacent
  rw [←adjacent]
  exact inverse (Nat.mod_lt _ pos)

private theorem found (F : Formula n) (a t : ℕ) (peak : Sturm.reading F a=true) :
    unseen F t a=0 := by cases t <;> simp [unseen,peak]

private theorem cut (F : Formula n) (a : Fin (4^n)) (mark : Sturm.reading F a=true)
    (t k : ℕ) (inside : k≤4^n) : unseen F t (position (4^n) a k) ≤ survival (4^n) t k := by
  have pos : 0<(4:ℕ)^n := by positivity
  induction t generalizing k with
  | zero =>
    by_cases inner : 0 < k ∧ k < 4^n
    · rw [show survival (4^n) 0 k=1 by simp [survival,after,active,inner]]
      exact (unseen_bounds ..).2
    · have endpoint : k=0 ∨ k=4^n := by omega
      have same : position (4^n) a k = a := by rcases endpoint with rfl|rfl <;> simp [position,Nat.mod_eq_of_lt a.isLt]
      rw [same,found _ _ _ mark]
      exact (survival_bounds ..).1
  | succ t ih =>
    by_cases inner : 0 < k ∧ k < 4^n
    · rw [survival,next]
      simp only [step,inner,and_self,if_true,unseen]
      split
      · exact div_nonneg (add_nonneg (survival_bounds _ t _).1 (survival_bounds _ t _).1) (by norm_num)
      · rw [retreat _ _ _ pos inner.1, advance _ _ _ pos]
        exact div_le_div_of_nonneg_right (add_le_add (ih (k-1) (by omega)) (ih (k+1) (by omega))) (by norm_num)
    · have endpoint : k=0 ∨ k=4^n := by omega
      have same : position (4^n) a k = a := by rcases endpoint with rfl|rfl <;> simp [position,Nat.mod_eq_of_lt a.isLt]
      rw [same,found _ _ _ mark]
      exact (survival_bounds ..).1

theorem any_first_hit (F : Formula n) (yes : 0<models F) (i : Fin (4^n)) (t : ℕ) :
    4*(t:ℚ)*unseen F t i ≤ ((4^n:ℕ):ℚ)^2 := by
  have witness : ∃ a : Fin (4^n), Sturm.reading F a=true := by
    by_contra! missing
    rw [←peak_count F] at yes
    simp [peak,missing] at yes
  obtain ⟨a,mark⟩ := witness
  obtain ⟨k,inside,same⟩ : ∃ k≤4^n, position (4^n) a k=i.val := by
    by_cases forward : a.val ≤ i.val
    · exact ⟨i.val-a.val,by omega,by simp [position,Nat.add_sub_of_le forward,Nat.mod_eq_of_lt i.isLt]⟩
    · refine ⟨4^n+i.val-a.val,by omega,?_⟩
      have wrap : a.val+(4^n+i.val-a.val)=i.val+4^n := by omega
      simp [position,wrap,Nat.mod_eq_of_lt i.isLt]
  have comparison := cut F a mark t k inside
  rw [same] at comparison
  have upper := survival_time (4^n) t k
  have bounded : potential (4^n) k ≤ ((4^n:ℕ):ℚ)^2/4 := by
    have h := potential_bound (4^n) k
    apply h.trans
    have small : active (4^n) k≤1 := by unfold active; split <;> norm_num
    exact (mul_le_mul_of_nonneg_left small (by positivity)).trans_eq (mul_one _)
  nlinarith only [mul_le_mul_of_nonneg_left comparison (Nat.cast_nonneg t : (0:ℚ)≤t),upper,bounded]

end PhysicalPnp.FoldedSAT.Pulse.Waiting
