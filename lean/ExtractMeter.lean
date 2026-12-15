import ExtractHead

/-! Charge list visits on the reduced program. Local scans include each
unary comparison and bounded doubling. A single input array may be
read many times. The meter prices each materialization anew. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false


namespace Loop.Binary
open Source Schedule Machine

open Serial

/-- This is a cost on an execution, not another program to run. The
calls to execute supply local register values to the counter. -/
def fee : Expr → Frame → ℕ
  | .const k,_ => lap k
  | .size,v => lap v.table.length
  | .top,v => lap (v.locals.getD 0 0)
  | .old a,v => fee a v.pop + lap (execute a v.pop)
  | .coin a,v => fee a v + coinFee v.tape (execute a v)
  | .op o a b,v => fee a v + fee b v + arithmeticFee o (execute a v) (execute b v)
  | .cond p a b,v =>
    fee p v + fee a v + fee b v +
      lap (max v.table.length (max (execute p v) (max (execute a v) (execute b v))))
  | .input i j b,v => fee i v + fee j v + fee b v +
      inputFee v.table (execute i v) (execute j v) (execute b v)
  | .total n body,v =>
    let u := execute n v
    let s := execute (.total n body) v
    fee n v + lap u + subtotal (fun i => fee body (v.push i) + lap (max u s)) u
  | .invoke C w t p s f,v =>
    let a := execute w v
    let b := execute t v
    let c := volume C a b
    let payload := fun d i j k => execute p (v.cell d i j k)
    let coins := fun i => execute s (v.push i)
    let supplied := subtotal (fun d => subtotal (fun i => subtotal (fun j => subtotal (fun k =>
      fee p (v.cell d i j k) + lap (max c (payload d i j k))) a) a) a) 15
    let written := subtotal (fun i => fee s (v.push i) + lap (max c (coins i))) b
    fee w v + fee t v + fee f v + supplied + written +
      callFee C a b (fill a payload) (fun i => (coins i : Bit)) (execute f v)

theorem total_fee {n body : Expr} (hn : Unary.basic n) (hb : Unary.basic body) (v : Frame)
    (hn' : ∀ u, fee n u ≤ n.serial u.semantic)
    (hb' : ∀ u, fee body u ≤ body.serial u.semantic) :
    fee (.total n body) v ≤ Expr.serial (.total n body) v.semantic := by
  rw [fee,Expr.serial]
  simp only [execute_eq n hn,execute_eq (.total n body) (show Unary.basic _ from ⟨hn,hb⟩),
    subtotal_eq]
  apply Nat.add_le_add (Nat.add_le_add (hn' v) (lap_le _))
  apply sum_le_sum
  intro i _
  rw [← Frame.growing]
  exact Nat.add_le_add (hb' _) (lap_le _)

set_option maxRecDepth 2048 in
theorem invoke_fee (C : Code) {w t p s f : Expr} (v : Frame)
    (hw : Unary.basic w) (ht : Unary.basic t) (hp : Unary.basic p)
    (hs : Unary.basic s) (hf : Unary.basic f)
    (hw' : ∀ u, fee w u ≤ w.serial u.semantic) (ht' : ∀ u, fee t u ≤ t.serial u.semantic)
    (hp' : ∀ u, fee p u ≤ p.serial u.semantic) (hs' : ∀ u, fee s u ≤ s.serial u.semantic)
    (hf' : ∀ u, fee f u ≤ f.serial u.semantic) :
    fee (.invoke C w t p s f) v ≤ Expr.serial (.invoke C w t p s f) v.semantic := by
  rw [fee,Expr.serial]
  simp only [execute_eq _ hw,execute_eq _ ht,execute_eq _ hf,execute_eq _ hp,execute_eq _ hs,
    subtotal_eq]
  apply Nat.add_le_add _ (call_bound _ _ _ _ _ _)
  apply Nat.add_le_add
  · apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hw' _) (ht' _)) (hf' _))
    refine sum_le_sum fun d _ => sum_le_sum fun i _ =>
      sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    rw [← Frame.cell_eq]
    exact Nat.add_le_add (hp' _) (lap_le _)
  · apply sum_le_sum
    intro i _
    rw [← Frame.growing]
    exact Nat.add_le_add (hs' _) (lap_le _)

#print axioms invoke_fee

set_option maxRecDepth 2048 in
theorem fee_le (a : Expr) (h : Unary.basic a) (v : Frame) :
    fee a v ≤ a.serial v.semantic := by
  induction a generalizing v with
  | const | size | top => exact lap_le _
  | old a ih =>
    rw [fee,Expr.serial,execute_eq a h,← Frame.shrinking]
    exact Nat.add_le_add (ih h _) (lap_le _)
  | coin a ih =>
    rw [fee,Expr.serial,execute_eq a h]
    exact Nat.add_le_add (ih h _) (coin_bound _ _)
  | op o a b ha hb =>
    rw [fee,Expr.serial,execute_eq _ h.2.1,execute_eq _ h.2.2]
    exact Nat.add_le_add (Nat.add_le_add (ha h.2.1 _) (hb h.2.2 _)) (arithmetic_bound _ _ _)
  | cond p a b hp ha hb =>
    rw [fee,Expr.serial,execute_eq _ h.1,execute_eq _ h.2.1,execute_eq _ h.2.2]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hp h.1 _) (ha h.2.1 _)) (hb h.2.2 _))
      (lap_le _)
  | input p a b hp ha hb =>
    rw [fee,Expr.serial,execute_eq _ h.1,execute_eq _ h.2.1,execute_eq _ h.2.2]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hp h.1 _) (ha h.2.1 _)) (hb h.2.2 _))
      (input_bound _ _ _ _)
  | total n b hn hb => exact total_fee h.1 h.2 _ (hn h.1) (hb h.2)
  | invoke C w t p s f hw ht hp hs hf =>
    obtain ⟨w',t',p',s',f'⟩ := h
    exact invoke_fee C v w' t' p' s' f' (hw w') (ht t') (hp p') (hs s') (hf f')

#print axioms fee_le

end Loop.Binary
end PublicExtraction
