import PhysicalPnp.FoldedPulseWaiting
import PhysicalPnp.IntervalWalkClock

/-! Time needed by an actual fair local search on aligned pulse samples.
The process stops on the first positive integer reading. Until that first
hit it agrees with a walker that waits extra ticks only at peaks. -/
namespace PhysicalPnp.FoldedSAT.Pulse.Waiting

open IntervalWalkClock
open RobustWitness (Formula)

def leftSite (J i : ℕ) := if i=0 then J-1 else i-1
def rightSite (J i : ℕ) := if i+1 < J then i+1 else 0

/-- Probability that no peak has been visited through the first t moves.
The initial site is read at time zero. -/
def unseen (F : Formula n) : ℕ → ℕ → ℚ
  | 0,i => if Sturm.reading F i then 0 else 1
  | t+1,i => if Sturm.reading F i then 0 else
      (unseen F t (leftSite (4^n) i)+unseen F t (rightSite (4^n) i))/2

theorem unseen_bounds (F : Formula n) (t i : ℕ) : 0 ≤ unseen F t i ∧ unseen F t i ≤ 1 := by
  induction t generalizing i with
  | zero => unfold unseen; split <;> norm_num
  | succ t ih =>
    unfold unseen
    split
    · norm_num
    · have l := ih (leftSite (4^n) i)
      have r := ih (rightSite (4^n) i)
      constructor <;> linarith

theorem dark_gap (F : Formula (n+1)) {i : ℕ} (low : 4^n ≤ i) (high : i < 3*4^n) :
    Sturm.reading F i = false := by
  have inside : i < 4^(n+1) := by rw [pow_succ]; omega
  rw [Sturm.reading_hit F inside]
  simp [Sturm.hit,Nat.not_lt.mpr low,Nat.not_le.mpr high]

private theorem no_exit (F : Formula (n+1)) (t i : ℕ) (range : i ≤ 2*4^n) :
    survival (2*4^n) t i ≤ unseen F t (4^n+i) := by
  induction t generalizing i with
  | zero =>
    by_cases h : 0 < i ∧ i < 2*4^n
    · have dark := dark_gap F (i:=4^n+i) (by omega) (by omega)
      simp [survival,after,active,h,unseen,dark]
    · rw [outside _ _ _ h]
      exact (unseen_bounds ..).1
  | succ t ih =>
    by_cases h : 0 < i ∧ i < 2*4^n
    · have width : 4^(n+1) = 4^n*4 := pow_succ _ _
      have dark := dark_gap F (i:=4^n+i) (by omega) (by omega)
      have prev : leftSite (4^(n+1)) (4^n+i) = 4^n+(i-1) := by
        unfold leftSite
        split <;> omega
      have following : rightSite (4^(n+1)) (4^n+i) = 4^n+(i+1) := by
        unfold rightSite
        split <;> omega
      have both := add_le_add (ih (i-1) (by omega)) (ih (i+1) (by omega))
      simp only [survival,next,step,h,and_self,if_true,unseen,dark,Bool.false_eq_true,if_false,prev,following]
      exact div_le_div_of_nonneg_right both (by norm_num)
    · rw [outside _ _ _ h]
      exact (unseen_bounds ..).1

/-- Even on a tautology, a fair walker released at the central grid site
needs probability p times 16^n ticks to see a first peak with probability p,
where the formula has n+1 packed variables. -/
theorem center_first_hit (F : Formula (n+1)) (t : ℕ) :
    (16:ℚ)^n*(1-unseen F t (2*4^n)) ≤ t := by
  have gap := no_exit F t (4^n) (by omega)
  have center := center_clock (4^n) t
  rw [←Nat.two_mul] at gap
  have scale : ((4:ℚ)^n)^2 = (16:ℚ)^n := by
    rw [←pow_mul,pow_mul']
    norm_num
  push_cast at center
  rw [scale] at center
  have pos : 0 ≤ (16:ℚ)^n := by positivity
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left gap 1) pos).trans center

theorem raw_center_first_hit (w : Word) (n t : ℕ) (dim : (RobustWitness.load w).names=n+1) :
    (16:ℚ)^n*(1-unseen (RobustWitness.load w).source t (2*4^n)) ≤ t := by
  generalize heq : RobustWitness.load w = b at *
  cases b with
  | mk names source =>
    dsimp at dim ⊢
    subst names
    exact center_first_hit source t

end PhysicalPnp.FoldedSAT.Pulse.Waiting
