import PhysicalPnp.ClauseSyndromeAvoid

/-! Indexed costs for the actual inclusion–exclusion tree. The union of the
fixed-one sites has at most k entries, independent of how many constraints
supplied them. Gaussian solutions are counted through rank, never enumerated. -/
namespace PhysicalPnp.ClauseSyndrome.Avoid

open ClauseLocalAffine (Equation)
open ClauseFrontierFlatCount

def fitBudget (k e : ℕ) := Rank.bound k (e+k)+18*(k+1)^2+2*(e+1)

private theorem rank_mono {a b : ℕ} (k : ℕ) (h : a≤b) : Rank.bound k a≤Rank.bound k b := by
  unfold Rank.bound ClauseLocalAffineWork.pivotBound
  gcongr

/-- Eight quadratic scan units in reserve pay for the union at each
internal node and the at-most-k+1-bit natural subtraction. -/
theorem tally_budget (es : List (Equation k)) (bad : List (Signal k)) (need : Signal k)
    (e : ℕ) (room : es.length≤e) :
    (tally es bad need).work+8*(k+1)^2≤2^bad.length*fitBudget k e := by
  induction bad generalizing need with
  | nil =>
    have h := Rank.report_work (pinned es (pins need))
    have len : (pinned es (pins need)).length≤e+k := by
      simp only [pinned,List.length_append,List.length_map]
      exact Nat.add_le_add room (pins_length _)
    have cap := h.trans (rank_mono k len)
    simp only [tally,List.length_nil,pow_zero,one_mul,fitBudget]
    omega
  | cons s ss ih =>
    have h := Nat.add_le_add (ih need) (ih (need∪s))
    simp only [tally,List.length_cons]
    rw [pow_succ (2 : ℕ) ss.length,Nat.mul_right_comm (2^ss.length) 2]
    omega

private theorem single (es : List (Equation k)) (bad : List (Signal k)) (e : ℕ) (room : es.length≤e) :
    (tally es bad ∅).work+8*(k+1)≤2^bad.length*fitBudget k e := by
  have h := tally_budget es bad ∅ e room
  have bigger : k+1≤(k+1)^2 := by nlinarith only [Nat.zero_le (k*k)]
  omega

theorem walk_budget (bad : List (Signal k)) (ids : List (Fin k)) (es : List (Equation k))
    (e : ℕ) (room : es.length+ids.length≤e) :
    (walk bad ids es).work≤1+ids.length*(2^bad.length*fitBudget k e) := by
  induction ids generalizing es with
  | nil => simp [walk]
  | cons i is ih =>
    let b := (tally (fix es i false) bad ∅).value==0
    have len (v : Bool) : (fix es i v).length=es.length+1 := rfl
    have num : es.length+is.length+1≤e := by simpa [Nat.add_assoc] using room
    have no := single (fix es i false) bad e (by rw [len]; omega)
    have next := ih (fix es i b) (by rw [len]; omega)
    change _ + (walk bad is (fix es i b)).work+8*(k+1)≤1+(is.length+1)*_
    rw [Nat.add_mul,one_mul]
    omega

theorem choose_budget (es : List (Equation k)) (bad : List (Signal k)) :
    (choose es bad).work ≤ 1+(k+1)*(2^bad.length*fitBudget k (es.length+k)) := by
  let P := 2^bad.length*fitBudget k (es.length+k)
  have test := single es bad (es.length+k) (by omega)
  have tail := walk_budget bad (List.finRange k) es (es.length+k) (by simp)
  rw [List.length_finRange] at tail
  change (choose es bad).work ≤1+(k+1)*P
  rw [Nat.add_mul,one_mul]
  change (tally es bad ∅).work+8*(k+1)≤P at test
  change _ ≤ 1+k*P at tail
  unfold choose
  dsimp only
  split <;> dsimp only [P] at * <;> omega

/-- Each of the r parity rows inspects k public columns. A linked-list
lookup costs at most k+1, and a membership probe may inspect r indices. -/
def setup (r k : ℕ) := 20*(r+1)^2*(k+1)^2

def countReport (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) : Rank.Report :=
  let result := tally (equations xs t) bad ∅
  ⟨result.value,result.fits,setup r xs.length+result.work⟩

def report (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    Job (Option (Signal xs.length)) :=
  let result := choose (equations xs t) bad
  ⟨result.value,result.fits,setup r xs.length+result.work⟩

@[simp] theorem count_value (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    (countReport xs bad t).value=count xs bad t := rfl

@[simp] theorem report_value (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    (report xs bad t).value=solve xs bad t := rfl

theorem count_fits (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    (countReport xs bad t).fits=2^bad.length := tally_fits ..

theorem report_fits (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    (report xs bad t).fits≤(xs.length+1)*2^bad.length := choose_fits ..

theorem report_fit_cases (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    (report xs bad t).fits=if count xs bad t=0 then 2^bad.length else (xs.length+1)*2^bad.length := by
  unfold report choose count
  dsimp only
  split <;> simp [tally_fits,walk_fits,Nat.add_mul,Nat.add_comm]

theorem count_work (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    (countReport xs bad t).work≤2^bad.length*(setup r xs.length+fitBudget xs.length r) := by
  have h := tally_budget (equations xs t) bad ∅ r (by simp)
  have setup_le := Nat.le_mul_of_pos_left (setup r xs.length) (Nat.two_pow_pos bad.length)
  change _ + (tally (equations xs t) bad ∅).work≤_
  rw [Nat.mul_add]
  omega

def budget (r k : ℕ) := setup r k+1+(k+1)*fitBudget k (r+k)

theorem report_work (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    (report xs bad t).work≤2^bad.length*budget r xs.length := by
  have h := choose_budget (equations xs t) bad
  rw [equations_length] at h
  have setup_le := Nat.le_mul_of_pos_left (setup r xs.length+1) (Nat.two_pow_pos bad.length)
  change _ + (choose (equations xs t) bad).work ≤ _
  unfold budget
  rw [Nat.mul_add,Nat.mul_left_comm (2^bad.length) (xs.length+1)]
  omega

theorem value_bits (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    (count xs bad t).size≤xs.length+1 := by
  simpa [count,Nat.size_pow] using Nat.size_le_size (count_cap (equations xs t) bad ∅)

end PhysicalPnp.ClauseSyndrome.Avoid
