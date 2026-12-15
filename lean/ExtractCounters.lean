import ExtractUnary

/-! A syntax-directed pass to leave just unary comparison and capped
doubling. Recomputations use exactly the original finite input and tape. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


namespace Unary

def basic : Expr → Prop
  | .top | .const _ | .size => True
  | .old a | .coin a => basic a
  | .op o a b => (o = .smaller ∨ o = .limited) ∧ basic a ∧ basic b
  | .cond p a b | .input p a b => basic p ∧ basic a ∧ basic b
  | .total n body => basic n ∧ basic body
  | .invoke _ w t p s f => basic w ∧ basic t ∧ basic p ∧ basic s ∧ basic f

def replaceOp (a b : Expr) : Op → Expr
  | .plus => add a b
  | .times => mul a b
  | .cut => minus a b
  | .quot => div a b
  | .rem => rem a b
  | .smaller => less a b
  | .eq => .cond (less a b) (.const 0) (.cond (less b a) (.const 0) (.const 1))
  | .larger => .cond (less a b) b a
  | .test => test a b
  | .width => width a
  | .rounded => rounded a
  | .limited => cap a b

theorem replace_ok (a b : Expr) (o : Op) (v : Env) :
    (replaceOp a b o).eval v = o.doOp (a.eval v) (b.eval v) := by
  cases o <;> simp only [replaceOp,Op.doOp,add_eval,mul_eval,minus_eval,div_eval,rem_eval,
    less_eval,test_eval,width_eval,rounded_eval,cap_eval]
  · simp only [Expr.eval,less_eval,flag_eq,flag]
    split_ifs <;> first | contradiction | omega
  · simp only [Expr.eval,less_eval,flag_eq]
    split <;> omega

theorem replace_basic {a b : Expr} (ha : basic a) (hb : basic b) (o : Op) :
    basic (replaceOp a b o) := by
  cases o <;> simp [replaceOp,rounded,width,test,rem,div,minus,mul,add,less,cap,basic,ha,hb]

def lower : Expr → Expr
  | .const k => .const k
  | .size => .size
  | .top => .top
  | .old a => .old (lower a)
  | .op o a b => replaceOp (lower a) (lower b) o
  | .coin a => .coin (lower a)
  | .input i j z => .input (lower i) (lower j) (lower z)
  | .cond g a b => .cond (lower g) (lower a) (lower b)
  | .total n body => .total (lower n) (lower body)
  | .invoke C w t p s f => .invoke C (lower w) (lower t) (lower p) (lower s) (lower f)

theorem lower_basic (e : Expr) : basic (lower e) := by
  induction e with
  | op o a b ha hb => exact replace_basic ha hb o
  | _ => simp_all only [lower,basic,and_self]

theorem lower_same (e : Expr) (v : Env) : (lower e).eval v = e.eval v := by
  induction e generalizing v with
  | op o a b ha hb => rw [lower,replace_ok,ha,hb,Expr.eval]
  | total n body hn hb =>
    rw [lower,Expr.eval,Expr.eval,hn]
    exact sum_congr rfl fun _ _ => hb _
  | _ => simp_all only [lower,Expr.eval]

def smallProgram (S : SearchCode) : Prop := basic S.length ∧ basic S.live ∧ basic S.digit

def compileCode (S : SearchCode) : SearchCode := ⟨lower S.length,lower S.live,lower S.digit⟩

theorem reduce (S : SearchCode) :
    smallProgram (compileCode S) ∧ (∀ n, (compileCode S).coins n = S.coins n) ∧
      ∀ n (M : CNF n) (r : Stream), (compileCode S).read M r = S.read M r := by
  exact ⟨⟨lower_basic _,lower_basic _,lower_basic _⟩,fun _ => lower_same _ _,
    fun n M r => by simp only [compileCode,SearchCode.read,lower_same]⟩

#print axioms reduce
end Unary
end Loop
end
end PublicExtraction
