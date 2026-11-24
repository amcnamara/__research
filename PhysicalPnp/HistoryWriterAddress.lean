import PhysicalPnp.HistoryWriterTemplate

/-! Direct access to a block of the Cook–Levin clause stream. A block address
is an ordinal in a sum of five rectangles. Decoding uses division and
remainders in the finite products. At most one original input bit is read.
Loading outside the public input uses comparisons with n and a subtraction,
without allocating a dummy input word. -/

namespace PhysicalPnp.HistoryWriter.Address

open Std.Sat HistoryCNF LocalCNF Template
open private Source Source.fixed Source.cert source pin from PhysicalPnp.HistoryCNF

abbrev Transition (k d : ℕ) := Fin d × Fin (2*d-1) × Fin k × Fin k × Fin k

abbrev Role (n k w d : ℕ) :=
  Fin n ⊕ Fin (w-1) ⊕ Fin (2*d+1) ⊕ Transition k d ⊕ Fin k

def count (n k w d : ℕ) := n+((w-1)+((2*d+1)+(d*((2*d-1)*(k*(k*k)))+k)))

private def pair {α β : Type} (a : α≃Fin m) (b : β≃Fin n) : (α×β)≃Fin (m*n) :=
  (a.prodCongr b).trans finProdFinEquiv

private def either {α β : Type} (a : α≃Fin m) (b : β≃Fin n) : (α⊕β)≃Fin (m+n) :=
  (a.sumCongr b).trans finSumFinEquiv

def address (n k w d : ℕ) : Role n k w d ≃ Fin (count n k w d) :=
  let id_ (r : ℕ) := Equiv.refl (Fin r)
  let gate := pair (id_ d) (pair (id_ _) (pair (id_ k) (pair (id_ k) (id_ k))))
  either (id_ n) (either (id_ _) (either (id_ _) (either gate (id_ k))))

private def outsideSource (n w : ℕ) (p : ℤ) : Source w :=
  if p<0 then .fixed .blank
  else if p.toNat=n then .fixed .delimiter
  else if h : p.toNat-(n+1)<w then .cert ⟨_,h⟩ else .fixed .blank

private theorem outside (n w : ℕ) (p : ℤ) (notInput : ¬(0≤p ∧ p.toNat<n)) :
    outsideSource n w p=source (List.replicate n false) w p := by
  by_cases neg : p<0
  · simp [outsideSource,source,neg]
  by_cases eq : p.toNat=n
  · simp [outsideSource,source,neg,eq,List.getElem_append_right]
  · have past : ¬ p.toNat<n+1 := by omega
    simp [outsideSource,source,neg,eq,past]

def load (D : LocalDevice) (e : D.State ≃ Fin k) (n w d : ℕ) (j : Fin (2*d+1)) :
    CNF (Name n k w d) :=
  let p : ℤ := (j.val:ℤ)-d
  if h : 0≤p ∧ p.toNat<n then port e (D.load (decide (p=0))) j ⟨p.toNat,h.2⟩
  else (pin e (D.load (decide (p=0))) j (outsideSource n w p)).relabel Sum.inr

theorem load_eq (D : LocalDevice) (e : D.State ≃ Fin k) (n w d : ℕ) (j : Fin (2*d+1)) :
    load D e n w d j=loading D e n w d j := by
  simp only [load,loading]
  split
  · rfl
  · rename_i h
    rw [outside _ _ _ h]

def block (D : LocalDevice) (e : D.State ≃ Fin k) (bits : Fin n→Bool) :
    Role n k w d → CNF (Name n k w d)
  | .inl i => [[(.inl i,bits i)]]
  | .inr (.inl j) =>
    [[(.inr (present ⟨j.val+1,by have := j.isLt; omega⟩),false),
      (.inr (present ⟨j.val,by have := j.isLt; omega⟩),true)]]
  | .inr (.inr (.inl j)) => load D e n w d j
  | .inr (.inr (.inr (.inl (r,j,a,b,c)))) =>
    [[(.inr (cell (r.castSucc,col j 0 (by decide),a)),false),
      (.inr (cell (r.castSucc,col j 1 (by decide),b)),false),
      (.inr (cell (r.castSucc,col j 2 (by decide),c)),false),
      (.inr (cell (r.succ,col j 0 (by decide),e (D.tick (e.symm a) (e.symm b) (e.symm c)))),true)]]
  | .inr (.inr (.inr (.inr z))) =>
    if D.read (e.symm z) then [] else [[(.inr (cell (Fin.last d,0,z)),false)]]

def get (D : LocalDevice) (e : D.State ≃ Fin k) (bits : Fin n→Bool) (i : Fin (count n k w d)) :
    CNF (Fin (n+variableCount k w d)) :=
  (block D e bits ((address n k w d).symm i)).relabel (index ..)

theorem records_get (D : LocalDevice) (e : D.State ≃ Fin k) (bits : Fin n→Bool) (i : Fin (count n k w d)) :
    records (get D e bits i) ≤ 11 := by
  rw [get,records_relabel]
  rcases (address n k w d).symm i with p | q | j | ⟨r,j,a,b,c⟩ | z
  · exact (by decide : 2≤11)
  · exact (by decide : 3≤11)
  · simp only [block,load]
    split
    · simp [port,records]
    · simp only [records_relabel]
      cases outsideSource n w ((j.val:ℤ)-d) <;> simp [pin,records]
  · exact (by decide : 5≤11)
  · cases h : D.read (e.symm z) <;> simp [block,h,records]

/-- Checking every numbered block is exactly the predicate of the original
input-pinned tableau, on each assignment individually. -/
theorem all_iff (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ)
    (a : Fin (x.length+variableCount k w d)→Bool) :
    (∀i : Fin (count x.length k w d), (get D e (fun i=>x[i.val]) i).eval a=true) ↔
      (formula D e x w d).eval a=true := by
  unfold get
  rw [← (address x.length k w d).forall_congr_left (p:=fun r=>(
    (block D e (fun i : Fin x.length=>x[i.val]) r).relabel (index x.length k w d)).eval a=true)]
  simp only [get,Equiv.symm_apply_apply,CNF.eval_relabel,formula,CNF.eval_append,
    Bool.and_eq_true,units,fixed,boundary,transitions,outputPins,eval_each]
  simp [Sum.forall,Prod.forall,block,load_eq,Function.comp_def,apply_ite,and_assoc]

theorem count_bound (n k w d : ℕ) : count n k w d ≤ n+recordBound k w d := by
  have kbound : k*(k*k)≤k*(k*(k*5)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have grid := Nat.mul_le_mul_left d (Nat.mul_le_mul (show 2*d-1≤2*d+1 by omega) kbound)
  simp only [count,recordBound]
  omega

/-- Direct ordinal addressing of cell names within the same numbered formula. -/
theorem cell_address (n k w d : ℕ) (r : Fin (d+1)) (j : Fin (2*d+1)) (q : Fin k) :
    (index n k w d (.inr (cell (r,j,q)))).val=n+2*w+r.val*((2*d+1)*k)+j.val*k+q.val := by
  change n+(w+(w+((q.val+k*j.val)+((2*d+1)*k)*r.val))) = _
  ring

end PhysicalPnp.HistoryWriter.Address
