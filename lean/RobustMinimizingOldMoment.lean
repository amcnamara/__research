import RobustOldWordTilt

/-! Summation over shared original bits at an attained original minimum. -/
namespace RobustLift.Positive
open RobustLift
set_option exponentiation.threshold 512

def minRoster (F : Formula n) (x : Nat → Bool) (free : List Nat) :=
  firsts (witnessSites F x)++free

def factoredSum (F : Formula n) (sites : List Nat) (d : FiveRow.Printer) (warm : Bool) :=
  total (fun bits => oldWordMass F (lookupTable false sites bits) d warm) (cube sites.length)

theorem budget_sizes (F : Formula n) (x : Nat → Bool) :
    oldLoss F x≤n ∧ n≤(gates F).length ∧ (gates F).length≤5*n := by
  have v := witness_budget F x
  have g := printed_gate_total F
  have low := total_le (List.finRange n) (fun _ => 1) (fun i => clauseGateCount (F i))
    (fun i _ => by change 1≤clauseGateCount (F i); unfold clauseGateCount; omega)
  have high := total_le (List.finRange n) (fun i => clauseGateCount (F i)) (fun _ => 5)
    (fun i _ => gate_count_cap (F i))
  simp only [total_const,List.length_finRange,Nat.one_mul,g] at low high
  exact ⟨by omega,low,high⟩

theorem sum_at_minimizers (F : Formula n) (x0 : Nat → Bool) (d : FiveRow.Printer)
    (minimum : ∀ x, oldLoss F x0≤oldLoss F x) (free : List Nat) :
    let p := nativeGateWeight d false true
    let q := nativeGateWeight d false false
    2^free.length*homogeneous p q (gates F).length (oldLoss F x0)≤
      factoredSum F (minRoster F x0 free) d false := by
  let names := minRoster F x0 free
  let chosen := (cube free.length).map (fun tail => (firsts (witnessSites F x0)).map x0++tail)
  let wt := fun bs => oldWordMass F (lookupTable false names bs) d false
  let w := homogeneous (nativeGateWeight d false true) (nativeGateWeight d false false) (gates F).length (oldLoss F x0)
  obtain ⟨count,unique,inCube⟩ := old_subcube_words F x0 free
  change chosen.length=2^free.length at count
  change chosen.Nodup at unique
  change ∀ bs ∈ chosen, bs.length=names.length ∧ oldLoss F (lookupTable false names bs)≤oldLoss F x0 at inCube
  change 2^free.length*w ≤ total wt (cube names.length)
  calc
    _ = total (fun _ => w) chosen := by rw [total_const,count,Nat.mul_comm]
    _ ≤ total wt chosen := by
      apply total_le; intro b hb
      have eq := Nat.le_antisymm (inCube b hb).2 (minimum _)
      have bound := (old_word_bounds F (lookupTable false names b) d).1
      rw [eq] at bound
      exact bound
    _ ≤ _ := subset_total wt _ _ unique (fun b hb => (cube_mem ..).mpr (inCube b hb).1)

private theorem high_identity (p q g v : Nat) :
    (5^v*(4^v)^249)*homogeneous p q g v=homogeneous ((5*4^249)*p) q g v := by
  unfold homogeneous
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm v 249]
  ac_rfl

/-- The high loss moment is dominated by the minimum after absorbing every gate-count
multiplicity into the failed-gate odds. -/
theorem high_word (F : Formula n) (x0 x : Nat → Bool) (d : FiveRow.Printer)
    (minimum : oldLoss F x0≤oldLoss F x) :
    let p := nativeGateWeight d false true
    let q := nativeGateWeight d false false
    let v := oldLoss F x0
    pressureScale^n*(oldWordMass F x d false*(4^(oldLoss F x))^249) ≤
      ((pressureScale+1)^n*(5^v*(4^v)^249))*homogeneous p q (gates F).length v := by
  let p := nativeGateWeight d false true
  let q := nativeGateWeight d false false
  let g := (gates F).length
  let l := oldLoss F x
  let v := oldLoss F x0
  have cap : l≤g := Nat.le_trans (budget_sizes F x).1 (budget_sizes F x).2.1
  have small := (native_clause_odds d).2.2.2
  have decay := homogeneous_gap (a:=(5*4^249)*p) (b:=q) (rows:=g) (cold:=v) (warm:=l) (e:=0)
    small (by simpa only [Nat.add_zero] using minimum) cap
  simp only [Nat.pow_zero,Nat.one_mul] at decay
  have norm := (old_word_bounds F x d).2.1
  change pressureScale^n*(oldWordMass F x d false*(4^l)^249)≤
    ((pressureScale+1)^n*(5^v*(4^v)^249))*homogeneous p q g v
  calc
    _ = (pressureScale^n*oldWordMass F x d false)*(4^l)^249 := by ac_rfl
    _ ≤ (((pressureScale+1)^n*5^l)*homogeneous p q g l)*(4^l)^249 := Nat.mul_le_mul_right _ norm
    _ = (pressureScale+1)^n*homogeneous ((5*4^249)*p) q g l := by rw [←high_identity]; ac_rfl
    _ ≤ (pressureScale+1)^n*homogeneous ((5*4^249)*p) q g v := Nat.mul_le_mul_left _ decay
    _ = _ := by rw [←high_identity]; ac_rfl

/-- The actual original-word normalization pays the full high moment. Free sites may be
listed in any order after the distinct pins chosen from the minimizing word. -/
theorem factored_minimum_bound (F : Formula n) (x0 : Nat → Bool) (d : FiveRow.Printer)
    (minimum : ∀ x, oldLoss F x0≤oldLoss F x) (free : List Nat) :
    let sites := minRoster F x0 free
    let v := oldLoss F x0
    let g := (gates F).length
    pressureScale^(1495*n)*(factoredSum F sites d true)^249 ≤
      ((2^(4*g+2*v)*factoredSum F sites d false)^249*(2^(n-v)*5^v))*(pressureScale+1)^(1495*n) := by
  let pins := firsts (witnessSites F x0)
  let sites := minRoster F x0 free
  let cells := cube sites.length
  let read := lookupTable false sites
  let w := fun bits => oldWordMass F (read bits) d false
  let hot := fun bits => oldWordMass F (read bits) d true
  let f := fun bits => 4^(oldLoss F (read bits))
  let z := total w cells
  let nextZ := total hot cells
  let v := oldLoss F x0
  let g := (gates F).length
  let step := 16^g
  let k := g+n
  let bump := pressureScale+1
  let minwt := homogeneous (nativeGateWeight d false true) (nativeGateWeight d false false) g v
  let highCost := 5^v*(4^v)^249
  let extra := 2^(n-v)*highCost
  have lower := sum_at_minimizers F x0 d minimum free
  change 2^free.length*minwt≤z at lower
  have covered : cells.length*minwt≤2^(n-v)*z := by
    have count : cells.length=2^pins.length*2^free.length := by
      change (cube (pins++free).length).length=_
      rw [cube_length,List.length_append,Nat.pow_add]
    rw [count,Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (distinct_pin_budget F x0)) lower
  have numbers := native_clause_odds d
  have ww : 0<minwt := Nat.mul_pos (Nat.pow_pos numbers.1)
    (Nat.pow_pos (Nat.lt_of_lt_of_le numbers.1 numbers.2.1))
  have zp : 0<z := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) ww) lower
  have highBound : pressureScale^n*total (fun b => w b*(f b)^249) cells≤z*extra*bump^n := by
    rw [←total_mul]
    have term := total_le cells (fun b => pressureScale^n*(w b*(f b)^249))
      (fun _ => (bump^n*highCost)*minwt)
      (fun b _ => high_word F x0 (read b) d (minimum _))
    rw [total_const] at term
    calc
      _ ≤ ((bump^n*highCost)*minwt)*cells.length := term
      _ = (bump^n*highCost)*(cells.length*minwt) := by ac_rfl
      _ ≤ (bump^n*highCost)*(2^(n-v)*z) := Nat.mul_le_mul_left _ covered
      _ = _ := by unfold extra; ac_rfl
  have localSum : pressureScale^k*nextZ≤(bump^k*step)*total (fun b => w b*f b) cells := by
    change pressureScale^k*total hot cells≤_
    rw [←total_mul,←total_mul]
    apply total_le; intro b _
    calc
      _ ≤ bump^k*step*f b*w b := (old_word_bounds F (read b) d).2.2
      _ = _ := by ac_rfl
  have localCharge : nextZ*z*pressureScale^k≤(z*step)*total (fun b => w b*f b) cells*bump^k := by
    calc
      _ = z*(pressureScale^k*nextZ) := by ac_rfl
      _ ≤ z*((bump^k*step)*total (fun b => w b*f b) cells) := Nat.mul_le_mul_left _ localSum
      _ = _ := by ac_rfl
  have assembled := collect_old_moment cells w f nextZ z step extra pressureScale bump k n 248
    zp localCharge highBound
  let used := k*249+n
  change pressureScale^used*nextZ^249≤((z*step)^249*extra)*bump^used at assembled
  have available : used≤1495*n := by
    have bound := (budget_sizes F x0).2.2
    change (g+n)*249+n≤1495*n
    change g≤5*n at bound
    omega
  have regroup : (z*step)^249*extra=(2^(4*g+2*v)*z)^249*(2^(n-v)*5^v) := by
    unfold step extra highCost
    have sixteen : (16:Nat)^g=2^(4*g) := by rw [Nat.pow_mul]
    have four : (4:Nat)^v=2^(2*v) := by rw [Nat.pow_mul]
    rw [sixteen,four,Nat.pow_add]
    simp only [Nat.mul_pow]
    ac_rfl
  rw [regroup] at assembled
  let finalCost := (2^(4*g+2*v)*z)^249*(2^(n-v)*5^v)
  change pressureScale^used*nextZ^249≤finalCost*bump^used at assembled
  change pressureScale^(1495*n)*nextZ^249≤finalCost*bump^(1495*n)
  have finish : used+(1495*n-used)=1495*n := by omega
  have spare := Nat.pow_le_pow_left (Nat.le_succ pressureScale) (1495*n-used)
  calc
    _ = (pressureScale^used*nextZ^249)*pressureScale^(1495*n-used) := by
      rw [←finish,Nat.pow_add,finish]; ac_rfl
    _ ≤ (finalCost*bump^used)*bump^(1495*n-used) := Nat.mul_le_mul assembled spare
    _ = _ := by rw [Nat.mul_assoc,←Nat.pow_add,finish]

end RobustLift.Positive
