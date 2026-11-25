import PhysicalPnp.RobustWitnessRaw

/-! A forward scan stores an orbit's outputs in a single reserved array.
Each update charges the supplied arithmetic meter, an indexed deposit and
the loop advance. The initial charge includes reserving the array cells. -/

namespace PhysicalPnp.FoldedSAT.Evaluator

open RobustWitness (Meter)

structure Bank (α β : Type*) (n : ℕ) where
  cells : Vector β n
  tip : α
  work : ℕ

def scan (stage : α→Meter (β×α)) (reserve : ℕ) (start : α) : (n : ℕ)→Bank α β n
  | 0 => ⟨⟨Array.emptyWithCapacity reserve,rfl⟩,start,reserve+2⟩
  | n+1 =>
    let bank := scan stage reserve start n
    let step := stage bank.tip
    ⟨bank.cells.push step.value.1,step.value.2,bank.work+step.work+2⟩

theorem scan_tip (stage : α→Meter (β×α)) (reserve : ℕ) (x : α) (n : ℕ) :
    (scan stage reserve x n).tip = (fun a=>(stage a).value.2)^[n] x := by
  induction n with
  | zero => rfl
  | succ n prev => simp only [scan,prev,Function.iterate_succ_apply']

theorem scan_cell (stage : α→Meter (β×α)) (reserve : ℕ) (x : α) (n : ℕ) (i : Fin n) :
    (scan stage reserve x n).cells.get i =
      (stage ((fun a=>(stage a).value.2)^[i.val] x)).value.1 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    by_cases early : i.val<n
    · change ((scan stage reserve x n).cells.push _)[i.val]=_
      rw [Vector.getElem_push_lt early]
      exact ih ⟨i.val,early⟩
    · have last : i=Fin.last n := Fin.ext (by have:=i.isLt; change i.val=n; omega)
      subst i
      change ((scan stage reserve x n).cells.push _)[n]=_
      rw [Vector.getElem_push_eq,scan_tip]
      rfl

theorem scan_work (stage : α→Meter (β×α)) (reserve : ℕ) (x : α) (n c : ℕ)
    (cost : ∀a,(stage a).work=c) : (scan stage reserve x n).work=reserve+2+n*(c+2) := by
  induction n with
  | zero => simp [scan]
  | succ n ih => simp only [scan,cost,ih,Nat.succ_mul]; omega

end PhysicalPnp.FoldedSAT.Evaluator
