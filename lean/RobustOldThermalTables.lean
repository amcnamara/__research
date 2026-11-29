import RobustIntactWeights
import RobustNativePositivePartition
import FiniteIntegerPowerMean

/-! Literal native odds and the private gate-failure profiles of one source clause. -/
namespace RobustLift.Positive
open RobustLift

abbrev ClausePrivate := Bool × Bool × Bool × Bool

/-- A negative literal has no private negation wire. Its unused lookup defaults to false. -/
def privateWords (a b c : Bool) : List ClausePrivate :=
  let choices := fun negative : Bool => if negative then [false] else [false,true]
  (choices a).flatMap fun h => (choices b).flatMap fun k => (choices c).flatMap fun l =>
    [false,true].map fun u => (h,k,l,u)

def privateLoss (a b c x y z : Bool) (v : ClausePrivate) :=
  localCost a b c x y z v.1 v.2.1 v.2.2.1 v.2.2.2

def clauseBit (a b c x y z : Bool) := ((!(x ^^ a) && !(y ^^ b)) && !(z ^^ c)).toNat

set_option maxRecDepth 16384 in
theorem private_profile (a b c x y z : Bool) :
    let choices := privateWords a b c
    let loss := privateLoss a b c x y z
    let best := clauseBit a b c x y z
    let g := 2+(!a).toNat+(!b).toNat+(!c).toNat
    choices.length≤16 ∧
    (∀ v ∈ choices,best≤loss v ∧ loss v≤g) ∧
    1≤(choices.filter (fun v => decide (loss v=best))).length ∧
    (choices.filter (fun v => decide (loss v=best))).length≤g^best := by
  exact (by decide : ∀ a b c x y z : Bool,
    (privateWords a b c).length≤16 ∧
    (∀ v ∈ privateWords a b c,clauseBit a b c x y z≤privateLoss a b c x y z v ∧
      privateLoss a b c x y z v≤2+(!a).toNat+(!b).toNat+(!c).toNat) ∧
    1≤((privateWords a b c).filter (fun v => decide (privateLoss a b c x y z v=clauseBit a b c x y z))).length ∧
    ((privateWords a b c).filter (fun v => decide (privateLoss a b c x y z v=clauseBit a b c x y z))).length≤
      (2+(!a).toNat+(!b).toNat+(!c).toNat)^(clauseBit a b c x y z)) a b c x y z

theorem literal_private_loss (F : Formula n) (i : Fin n) (v : Wire n → Bool) (root : v .zero=false) :
    let c := F i
    total (fun j => gateLoss (atGate F (i,j)) v) (nodes c)=
      privateLoss c.1.negative c.2.1.negative c.2.2.negative
        (v (.input c.1.site)) (v (.input c.2.1.site)) (v (.input c.2.2.site))
        (v (.negated i 0),v (.negated i 1),v (.negated i 2),v (.both i)) :=
  program_cost F i v root

namespace Native

set_option maxRecDepth 16384
set_option exponentiation.threshold 512

def flagNum (a b : Nat) := 4*a^2*b^2*(b^4+a^4)
def flagDen (a b : Nat) := b^8+6*a^4*b^4+a^8

theorem flag_odds (d : FiveRow.Printer) :
    let a := bad (activityTable d)
    let b := good (activityTable d)
    flagDen a b < 2^504*flagNum a b ∧ 2^502*flagNum a b < flagDen a b := by
  cases d <;> decide

theorem gate_tilt (d : FiveRow.Printer) (err : Bool) :
    let a := bad (activityTable d)
    let b := good (activityTable d)
    2^480*gatePolynomial (2*a) b err ≤
      (2^480+1)*2^(4+2*err.toNat)*gatePolynomial a b err := by
  cases d <;> cases err <;> decide

end Native
end RobustLift.Positive
