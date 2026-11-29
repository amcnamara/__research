import RobustLiteralClauseTilt
import RobustOldSubcube
import OldLossMomentTransfer

/-! Multiply independently summed clause factors while retaining the same original word. -/
namespace RobustLift.Positive
open RobustLift
open IndependentBlockSum (product)

def listProd (xs : List α) (f : α → Nat) := product (xs.map f)

theorem listProd_le (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x≤g x) :
    listProd xs f≤listProd xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons k ks ih => exact Nat.mul_le_mul (h _ (by simp)) (ih (fun y hy => h _ (by simp [hy])))

theorem listProd_mul (xs : List α) (f g : α → Nat) :
    listProd xs (fun x => f x*g x)=listProd xs f*listProd xs g := by
  induction xs with
  | nil => simp [listProd,product]
  | cons x xs ih =>
    change (f x*g x)*listProd xs (fun y => f y*g y)=(f x*listProd xs f)*(g x*listProd xs g)
    rw [ih]; ac_rfl

theorem listProd_pow (xs : List α) (a : Nat) (f : α → Nat) :
    listProd xs (fun x => a^(f x))=a^(total f xs) := by
  induction xs with
  | nil => simp [listProd,product,total]
  | cons x xs ih =>
    change a^(f x)*listProd xs (fun y => a^(f y))=a^(f x+total f xs)
    rw [ih,Nat.pow_add]

theorem listProd_constant (xs : List α) (k : Nat) : listProd xs (fun _ => k)=k^xs.length := by
  induction xs with
  | nil => simp [listProd,product]
  | cons x xs ih =>
    change k*listProd xs (fun _ => k)=k^(xs.length+1)
    rw [ih,Nat.pow_succ,Nat.mul_comm]

theorem listProd_hom (xs : List α) (p q : Nat) (g f : α → Nat) (cap : ∀ x ∈ xs, f x≤g x) :
    listProd xs (fun x => homogeneous p q (g x) (f x))=homogeneous p q (total g xs) (total f xs) := by
  induction xs with
  | nil => simp [listProd,product,total,homogeneous]
  | cons x xs ih =>
    have atx := cap x (by simp)
    have tail := fun y (hy : y ∈ xs) => cap y (List.mem_cons_of_mem x hy)
    have sum := total_le xs f g tail
    change homogeneous p q (g x) (f x)*listProd xs _=homogeneous p q (g x+total g xs) (f x+total f xs)
    rw [ih tail]
    unfold homogeneous
    rw [show g x+total g xs-(f x+total f xs)=(g x-f x)+(total g xs-total f xs) by omega,
      Nat.pow_add,Nat.pow_add]; ac_rfl

theorem printed_gate_total (F : Formula n) :
    total (fun i => clauseGateCount (F i)) (List.finRange n)=(gates F).length := by
  have expand (is : List (Fin n)) :
      total (fun i => clauseGateCount (F i)) is =
        (is.flatMap (fun i => (nodes (F i)).map (fun j => (i,j)))).length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [total,List.flatMap_cons,List.length_append,List.length_map,node_count,ih]
  exact expand _

def oldWordMass (F : Formula n) (x : Nat → Bool) (d : FiveRow.Printer) (warm : Bool) :=
  listProd (List.finRange n) (fun i =>
    clauseMass (F i) x (nativeGateWeight d warm true) (nativeGateWeight d warm false))

theorem old_word_bounds (F : Formula n) (x : Nat → Bool) (d : FiveRow.Printer) :
    let p := nativeGateWeight d false true
    let q := nativeGateWeight d false false
    let g := (gates F).length
    let v := oldLoss F x
    let w := homogeneous p q g v
    let cold := oldWordMass F x d false
    let warm := oldWordMass F x d true
    w≤cold ∧ pressureScale^n*cold≤((pressureScale+1)^n*5^v)*w ∧
    pressureScale^(g+n)*warm≤(pressureScale+1)^(g+n)*16^g*4^v*cold := by
  let rows := List.finRange n
  let ar := fun i => clauseGateCount (F i)
  let cost := fun i => failed x (F i)
  let p := nativeGateWeight d false true
  let q := nativeGateWeight d false false
  let w := fun i => homogeneous p q (ar i) (cost i)
  let mass := fun t i => clauseMass (F i) x (nativeGateWeight d t true) (nativeGateWeight d t false)
  have len : rows.length=n := List.length_finRange
  have gt : total ar rows=(gates F).length := printed_gate_total F
  have sz : total (fun i => ar i+1) rows=(gates F).length+n := by rw [total_add,total_const,gt,len,Nat.one_mul]
  have vt : total cost rows=oldLoss F x := rfl
  have fh (i : Fin n) (_ : i ∈ rows) : cost i≤ar i := by
    have one : ∀ b : Bool, b.toNat≤1 := by decide
    have le := one ((failedLit x (F i).1 && failedLit x (F i).2.1) && failedLit x (F i).2.2)
    change failed x (F i)≤clauseGateCount (F i)
    unfold failed clauseGateCount
    omega
  have prodw : listProd rows w=homogeneous p q (gates F).length (oldLoss F x) := by
    rw [←gt,←vt]; exact listProd_hom rows p q ar cost fh
  have minimize := listProd_le rows w (mass false) (fun i _ => (cold_clause_bounds (F i) x d).1)
  have normalize := listProd_le rows (fun i => pressureScale*mass false i)
    (fun i => ((pressureScale+1)*5^(cost i))*w i) (fun i _ => (cold_clause_bounds (F i) x d).2.1)
  have doubling := listProd_le rows (fun i => pressureScale^(ar i+1)*mass true i)
    (fun i => (pressureScale+1)^(ar i+1)*16^(ar i)*4^(cost i)*mass false i)
    (fun i _ => warm_clause_bound (F i) x d)
  rw [prodw] at minimize
  simp only [listProd_mul,listProd_constant,listProd_pow,prodw,len,vt] at normalize
  simp only [listProd_mul,listProd_pow,sz,gt,vt] at doubling
  exact ⟨minimize,normalize,doubling⟩

end RobustLift.Positive
