import PhysicalPnp.TourSwitchClauseTracePrecision

/-! At one explicit observation time the difference nearly attains the
uniform exponential bound. The original pair is distinguished by reading
its third bit. -/
namespace PhysicalPnp.TourSwitchClauseRouter.RareSector

open Std.Sat Equiv Equiv.Perm

private theorem target_failures (n : ℕ) (sign : Bool) :
    EqualityChainCut.violations (formula n sign) (target n)=if sign then 0 else 1 := by
  have base : EqualityChainCut.violations (pinned (target n)) (target n)=0 :=
    (HotReadout.violations_zero ..).2 ((pinned_eval ..).2 rfl)
  cases sign
  · have neg : (negativeRow n).eval (target n)=false := Bool.eq_false_iff.mpr (fun h=>(negative_eval ..).1 h rfl)
    have off : (extra n false).eval (target n)=false := by
      change ((true==false) || (negativeRow n).eval (target n))=false
      rw [neg]; rfl
    simpa [formula,EqualityChainCut.violations,off] using base
  · exact (HotReadout.violations_zero ..).2 ((eval ..).2 ⟨rfl,rfl⟩)

private theorem threshold (n : ℕ) :
    let d:=D (formula n true)
    let s:=slots (formula n true)
    0<s ∧ 2*s<d := by
  have two:2≤(formula n true).length+1 := by simp [formula]
  have sp:= (slot_prime (formula n true)).two_le
  have twice := Nat.mul_le_mul_left (slots (formula n true)+1) two
  dsimp only [D,states]
  omega

theorem target_returns (n : ℕ) (sign : Bool) :
    let d:=D (formula n true)
    (returnSites (action n sign (target n)) d).card=if sign then d else slots (formula n true) := by
  let d:=D (formula n true)
  let s:=slots (formula n true)
  obtain ⟨sp,twice⟩:=threshold n
  have paired : D (formula n sign)=d := by simp only [D,d,same_slots n sign]; rfl
  have calcRows:=returns_formula (formula n sign) (target n) d
  simp only [target_failures,same_slots n sign,paired] at calcRows
  change (returnSites (action n sign (target n)) d).card=_
  change (returnSites (action n sign (target n)) d).card=_ at calcRows
  have no : ¬(d-s)∣d := by
    intro hit
    have less : d-s<d := Nat.sub_lt (by dsimp [d]; omega) sp
    have sub : d-s∣d-(d-s) := Nat.dvd_sub hit dvd_rfl
    have reduced : d-(d-s)=s := by dsimp [d,s] at *; omega
    rw [reduced] at sub
    have bad:=Nat.le_of_dvd sp sub
    dsimp [d,s] at *; omega
  change ¬ d-slots (formula n true)∣d at no
  cases sign <;> simpa only [Bool.false_eq_true,ite_false,ite_true,mul_zero,mul_one,Nat.sub_zero,dvd_refl,if_neg no] using calcRows

theorem clock_time (n : ℕ) :
    let d:=D (formula n true)
    let s:=slots (formula n true)
    traceSignal n true d-traceSignal n false d=(1-(s:ℝ)/d)/(2:ℝ)^(n+1) := by
  let d:=D (formula n true)
  have pos : 0<(d:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) (site_count_two _))
  have observed (sign : Bool) : traceSignal n sign d=meanResponse n sign (returnFraction n d) :=
    (fraction_on_file n d sign).symm
  have values (sign : Bool) : returnFraction n d (action n sign (target n))=
      if sign then 1 else (slots (formula n true):ℝ)/d := by
    unfold returnFraction
    rw [show Fintype.card (labels n)=d from site_card ..,target_returns]
    cases sign with
    | false=>rfl
    | true=>exact div_self pos.ne'
  change traceSignal n true d-traceSignal n false d=_
  rw [observed true,observed false,mean_difference n (returnFraction n d)
    (fun e p=>by unfold returnFraction; rw [return_count_congr]),values true,values false]
  rfl

end PhysicalPnp.TourSwitchClauseRouter.RareSector
