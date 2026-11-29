import RobustOldThermalTables

/-! Homogeneous clause-private weights at the two actual activities. -/
namespace RobustLift.Positive
open RobustLift
set_option maxRecDepth 16384
set_option exponentiation.threshold 512

def pressureScale := 2^480
def clauseGateCount (c : Clause) :=
  2+(!c.1.negative).toNat+(!c.2.1.negative).toNat+(!c.2.2.negative).toNat

def options (c : Clause) := privateWords c.1.negative c.2.1.negative c.2.2.negative

def optionLoss (c : Clause) (x : Nat → Bool) :=
  privateLoss c.1.negative c.2.1.negative c.2.2.negative
    (x c.1.site) (x c.2.1.site) (x c.2.2.site)

def clauseMass (c : Clause) (x : Nat → Bool) (wrong right : Nat) :=
  total (fun v => homogeneous wrong right (clauseGateCount c) (optionLoss c x v)) (options c)

theorem node_count (c : Clause) : (nodes c).length=clauseGateCount c := by
  cases a : c.1.negative <;> cases b : c.2.1.negative <;> cases d : c.2.2.negative <;>
    simp [nodes,clauseGateCount,a,b,d]

theorem gate_count_cap (c : Clause) : clauseGateCount c≤5 := by
  cases a : c.1.negative <;> cases b : c.2.1.negative <;> cases d : c.2.2.negative <;>
    simp [clauseGateCount,a,b,d]

def nativeGateWeight (d : FiveRow.Printer) (doubled err : Bool) :=
  let a := Native.bad (Native.activityTable d)
  let b := Native.good (Native.activityTable d)
  gatePolynomial (if doubled then 2*a else a) b err

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 512 in
theorem native_clause_odds (d : FiveRow.Printer) :
    let p := nativeGateWeight d false true
    let q := nativeGateWeight d false false
    0<p ∧ p≤q ∧ (16*pressureScale*4^5)*p≤q ∧ (5*4^249)*p≤q := by
  cases d <;> decide

theorem native_warm_odds (d : FiveRow.Printer) :
    pressureScale*nativeGateWeight d true true ≤
      ((pressureScale+1)*16)*(4*nativeGateWeight d false true) ∧
    pressureScale*nativeGateWeight d true false ≤
      ((pressureScale+1)*16)*nativeGateWeight d false false := by
  cases d <;> decide

private theorem min_sum (vs : List α) (f : α → Nat) (v w : Nat) :
    total (fun x => if f x=v then w else 0) vs =
      (vs.filter (fun x => decide (f x=v))).length*w := by
  induction vs with
  | nil => simp [total]
  | cons x xs ih =>
    by_cases h : f x=v <;> simp [total,List.filter_cons,h,ih,Nat.add_mul,Nat.add_comm]

/-- Simultaneously control the normalization and the factor-four tilt over all private
words of one literal clause. The original Boolean inputs are shared, arbitrary bits. -/
theorem cold_clause_bounds (c : Clause) (x : Nat → Bool) (d : FiveRow.Printer) :
    let p := nativeGateWeight d false true
    let q := nativeGateWeight d false false
    let g := clauseGateCount c
    let v := failed x c
    let w := homogeneous p q g v
    let z := clauseMass c x p q
    w≤z ∧ pressureScale*z≤((pressureScale+1)*5^v)*w ∧
      pressureScale*clauseMass c x (4*p) q≤((pressureScale+1)*4^v)*z := by
  let p := nativeGateWeight d false true
  let q := nativeGateWeight d false false
  let g := clauseGateCount c
  let v := failed x c
  let f := optionLoss c x
  let vs := options c
  let w := homogeneous p q g v
  let wt := fun y => homogeneous p q g (f y)
  let z := total wt vs
  let hits := (vs.filter (fun y => decide (f y=v))).length
  change w≤z ∧ pressureScale*z≤((pressureScale+1)*5^v)*w ∧
    pressureScale*clauseMass c x (4*p) q≤((pressureScale+1)*4^v)*z
  obtain ⟨size,range,hit,mult⟩ := private_profile c.1.negative c.2.1.negative c.2.2.negative
    (x c.1.site) (x c.2.1.site) (x c.2.2.site)
  change vs.length≤16 at size
  change ∀ y ∈ vs, v≤f y ∧ f y≤g at range
  change 1≤hits at hit
  change hits≤g^v at mult
  obtain ⟨pos,le,odds,_⟩ := native_clause_odds d
  change 0<p at pos
  change p≤q at le
  change (16*pressureScale*4^5)*p≤q at odds
  have small (y : ClausePrivate) (hy : y ∈ vs) (neq : f y≠v) :
      (16*pressureScale*4^5)*wt y≤w := by
    obtain ⟨low,high⟩ := range y hy
    have decay := homogeneous_gap (a:=p) (b:=q) (cold:=v) (e:=1) le (by omega : v+1≤f y) high
    simp only [Nat.pow_one] at decay
    apply Nat.le_of_mul_le_mul_left (c:=p) _ pos
    calc
      _ = ((16*pressureScale*4^5)*p)*wt y := by ac_rfl
      _ ≤ q*wt y := Nat.mul_le_mul_right _ odds
      _ ≤ _ := decay
  have counted := min_sum vs f v w
  change total (fun y => if f y=v then w else 0) vs=hits*w at counted
  have minWeight : w≤z := by
    calc
      w = 1*w := (Nat.one_mul _).symm
      _ ≤ hits*w := Nat.mul_le_mul_right _ hit
      _ = _ := counted.symm
      _ ≤ z := total_le vs _ wt (by intro y _; split <;> simp_all [wt,w])
  have bounds := total_le vs (fun y => (16*pressureScale)*wt y)
    (fun y => (16*pressureScale)*(if f y=v then w else 0)+w) (by
      intro y hy
      by_cases eq : f y=v
      · simp [wt,w,eq]
      · simp only [if_neg eq,Nat.mul_zero,Nat.zero_add]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 16*pressureScale≤16*pressureScale*4^5)) (small y hy eq))
  rw [total_mul,total_add,total_mul,counted,total_const] at bounds
  have countCap := Nat.mul_le_mul_left w size
  have norm : pressureScale*z≤((pressureScale+1)*5^v)*w := by
    apply Nat.le_of_mul_le_mul_left (c:=16) _ (by decide)
    calc
      _ = (16*pressureScale)*z := by ac_rfl
      _ ≤ (16*pressureScale)*(hits*w)+w*vs.length := bounds
      _ ≤ (16*pressureScale)*(5^v*w)+w*16 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.le_trans mult (Nat.pow_le_pow_left (gate_count_cap c) v)))) countCap
      _ ≤ _ := by
        have one : 1≤5^v := Nat.pow_pos (by decide)
        have tmp := Nat.mul_le_mul_left (w*16) one
        simp only [Nat.mul_one] at tmp
        simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add]
        exact Nat.add_le_add (by apply Nat.le_of_eq; ac_rfl)
          (by simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using tmp)
  refine ⟨minWeight,norm,?_⟩
  have tilted (y : ClausePrivate) : homogeneous (4*p) q g (f y)=4^(f y)*wt y := by
    simp only [wt,homogeneous,Nat.mul_pow]; ac_rfl
  have bounds2 := total_le vs (fun y => (16*pressureScale)*homogeneous (4*p) q g (f y))
    (fun y => ((16*pressureScale)*4^v)*wt y+w) (by
      intro y hy
      change (16*pressureScale)*homogeneous (4*p) q g (f y)≤((16*pressureScale)*4^v)*wt y+w
      rw [tilted]
      by_cases eq : f y=v
      · rw [eq,←Nat.mul_assoc]; exact Nat.le_add_right _ _
      · apply Nat.le_trans _ (Nat.le_add_left _ _)
        rw [←Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (Nat.le_trans (range y hy).2 (gate_count_cap c))))) (small y hy eq))
  rw [total_mul,total_add,total_mul,total_const] at bounds2
  have wz : w≤4^v*z := Nat.le_trans minWeight (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  apply Nat.le_of_mul_le_mul_left (c:=16) _ (by decide)
  calc
    _ = (16*pressureScale)*clauseMass c x (4*p) q := by ac_rfl
    _ ≤ ((16*pressureScale)*4^v)*z+w*vs.length := bounds2
    _ ≤ ((16*pressureScale)*4^v)*z+(4^v*z)*16 := Nat.add_le_add_left (Nat.mul_le_mul wz size) _
    _ = _ := by simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add]; ac_rfl

private theorem scale_homogeneous (a b a' b' s t g f : Nat) (bound : f≤g)
    (left : s*a'≤t*a) (right : s*b'≤t*b) :
    s^g*homogeneous a' b' g f≤t^g*homogeneous a b g f := by
  have split : f+(g-f)=g := by omega
  have pull (k x y : Nat) :
      (k*x)^f*(k*y)^(g-f)=k^g*homogeneous x y g f := by
    unfold homogeneous
    rw [Nat.mul_pow,Nat.mul_pow,←split,Nat.pow_add]
    rw [split]
    ac_rfl
  rw [←pull s a' b',←pull t a b]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left left _) (Nat.pow_le_pow_left right _)

/-- Changing the activity and summing private choices costs a factor four per original
failure in addition to the constant per-gate factor and the finite perturbation. -/
theorem warm_clause_bound (c : Clause) (x : Nat → Bool) (d : FiveRow.Printer) :
    let cold := clauseMass c x (nativeGateWeight d false true) (nativeGateWeight d false false)
    let warm := clauseMass c x (nativeGateWeight d true true) (nativeGateWeight d true false)
    let g := clauseGateCount c
    pressureScale^(g+1)*warm ≤
      (pressureScale+1)^(g+1)*16^g*4^(failed x c)*cold := by
  let g := clauseGateCount c
  let p := nativeGateWeight d false true
  let q := nativeGateWeight d false false
  let p' := nativeGateWeight d true true
  let q' := nativeGateWeight d true false
  let common := (pressureScale+1)*16
  have left : pressureScale*p'≤common*(4*p) := (native_warm_odds d).1
  have right : pressureScale*q'≤common*q := (native_warm_odds d).2
  have caps := private_profile c.1.negative c.2.1.negative c.2.2.negative
    (x c.1.site) (x c.2.1.site) (x c.2.2.site)
  have inside : pressureScale^g*clauseMass c x p' q'≤common^g*clauseMass c x (4*p) q := by
    unfold clauseMass
    rw [←total_mul,←total_mul]
    apply total_le; intro y hy
    exact scale_homogeneous (4*p) q p' q' pressureScale common g (optionLoss c x y)
      (caps.2.1 y hy).2 left right
  have tilt := (cold_clause_bounds c x d).2.2
  change pressureScale^(g+1)*clauseMass c x p' q'≤
    (pressureScale+1)^(g+1)*16^g*4^(failed x c)*clauseMass c x p q
  calc
    _ = pressureScale*(pressureScale^g*clauseMass c x p' q') := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ pressureScale*(common^g*clauseMass c x (4*p) q) := Nat.mul_le_mul_left _ inside
    _ = common^g*(pressureScale*clauseMass c x (4*p) q) := by ac_rfl
    _ ≤ common^g*(((pressureScale+1)*4^(failed x c))*clauseMass c x p q) := Nat.mul_le_mul_left _ tilt
    _ = _ := by rw [Nat.pow_succ]; unfold common; rw [Nat.mul_pow]; ac_rfl

end RobustLift.Positive
