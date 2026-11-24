import PhysicalPnp.IncidenceBagFormulaMount
import PhysicalPnp.IncidenceBagWork

/-! Indexed implementation of chart emission. Single-node vector work includes
allocation, reading, and writing each entry. A permutation lookup may copy and
scan its whole variable vector once per output. Joining charges the actual
length of each left list traversed, including the pass to measure those lists.
Names are references in this pass. Bit comparisons are charged by the validator. -/
namespace PhysicalPnp.IncidenceBag.Formula.Setup

open Work (Term Job)
open private box from PhysicalPnp.IncidenceBagFormulaMount

def sizeReport : Term v c → Job ℕ
  | .leaf=>⟨0,1⟩
  | .newVar t | .newClause t | .literal _ _ _ t | .forgetClause t | .permute _ _ t=>
    let s:=sizeReport t; ⟨s.value,s.work+1⟩
  | .forgetVar t=>let s:=sizeReport t; ⟨s.value+1,s.work+1⟩
  | .join l r=>let a:=sizeReport l; let b:=sizeReport r; ⟨a.value+b.value,a.work+b.work+1⟩

@[simp] theorem size_value (t : Term v c) : (sizeReport t).value=slots t := by
  induction t <;> simp_all [sizeReport,slots]

@[simp] theorem size_work (t : Term v c) : (sizeReport t).work=Work.nodes t := by
  induction t <;> simp_all [sizeReport,Work.nodes]

theorem node_agreement (t : Term v c) : Work.nodes t=nodes (Work.tree t) := by
  induction t <;> simp_all [Work.nodes,Work.tree,nodes]

theorem stored_nodes_le (t : Term v c) : Work.nodes t ≤ footprint t := (node_agreement t) ▸ nodes_fit t

def links (m : Material c) := m.closed.length + ∑j,(m.boxes.get j).length

theorem links_fit (key : ℕ→ℕ) (t : Term v c) (live : Vector ℕ v) (base : ℕ) :
    links (emit key t live base) ≤ footprint t := by
  have h:=emitted_records key t live base
  simp only [links,Material.view,payload] at h ⊢
  omega

def vectorCost (v c : ℕ) := 10*(v+c+2)^2

private def next (old : Job A) (cost : ℕ) (f : A→B) : Job B := ⟨f old.value,old.work+cost⟩

/-- Per-node quadratic allowance covers eager vectors and every indexed
inverse-order scan. Additional traversals of a complete subtree and every
copied link at a join are explicitly charged at their actual sizes. -/
def emitReport (key : ℕ→ℕ) {v c : ℕ} (t : Term v c) (live : Vector ℕ v) (base : ℕ) : Job (Material c) :=
  let fee:=vectorCost v c
  match t with
  | .leaf=>⟨⟨[],box Fin.elim0⟩,fee⟩
  | .newVar s=>next (emitReport key s (box (Fin.tail live.get)) base) fee id
  | .newClause s=>next (emitReport key s live base) fee
    (fun p=>⟨p.closed,box (Fin.cons [] p.boxes.get)⟩)
  | .literal i j sign s=>next (emitReport key s live base) fee
    (fun p=>⟨p.closed,box (Function.update p.boxes.get j ((live.get i,sign)::p.boxes.get j))⟩)
  | .forgetVar s=>
    let count:=sizeReport s
    next (emitReport key s (box (Fin.cons (key (base+count.value)) live.get)) base) (fee+count.work) id
  | .forgetClause s=>next (emitReport key s live base) fee
    (fun p=>⟨p.boxes.get 0::p.closed,box (Fin.tail p.boxes.get)⟩)
  | .join l r=>
    let count:=sizeReport l
    let p:=emitReport key l live base
    let q:=emitReport key r live (base+count.value)
    ⟨⟨p.value.closed++q.value.closed,box (fun j=>p.value.boxes.get j++q.value.boxes.get j)⟩,
        p.work+q.work+count.work+3*links p.value+fee⟩
  | .permute σ τ s=>next (emitReport key s (box (live.get ∘ inverseSlot σ)) base) fee
    (fun p=>⟨p.closed,box (p.boxes.get ∘ τ.slots.get)⟩)

@[simp] theorem emit_value (key : ℕ→ℕ) (t : Term v c) (live : Vector ℕ v) (base : ℕ) :
    (emitReport key t live base).value=emit key t live base := by
  induction t generalizing base <;> simp_all [emitReport,emit,next]

def nodeBudget (S : ℕ) := 10*(S+2)^2+4*S

private theorem fee_le (h:v+c≤S) : vectorCost v c ≤ 10*(S+2)^2 := by unfold vectorCost; gcongr

theorem emit_work (key : ℕ→ℕ) (t : Term v c) (live : Vector ℕ v) (base S : ℕ)
    (room : footprint t ≤ S) : (emitReport key t live base).work ≤ Work.nodes t*nodeBudget S := by
  induction t generalizing base with
  | leaf=>simp only [emitReport,Work.nodes,one_mul]; exact (fee_le (by omega : 0+0≤S)).trans (Nat.le_add_right ..)
  | @forgetVar v c t ih=>
    have fit:=room; simp only [footprint] at fit
    have child:=ih (box (Fin.cons (key (base+slots t)) live.get)) base (by omega)
    have n:Work.nodes t≤S:=(stored_nodes_le t).trans (by omega)
    have f:=fee_le (S:=S) (show v+c≤S by omega)
    simp only [emitReport,next,size_work,size_value,Work.nodes,Nat.succ_mul]
    unfold nodeBudget at *; omega
  | @join v c l r il ir=>
    have fit:=room; simp only [footprint] at fit
    have left:=il live base (by omega)
    have right:=ir live (base+slots l) (by omega)
    have n:Work.nodes l≤S:=(stored_nodes_le l).trans (by omega)
    have a:links (emit key l live base)≤S:=(links_fit ..).trans (by omega)
    have f:=fee_le (S:=S) (show v+c≤S by omega)
    simp only [emitReport,emit_value,size_work,size_value,Work.nodes,Nat.succ_mul,Nat.add_mul]
    unfold nodeBudget at *; omega
  | newVar t ih | newClause t ih | literal _ _ _ t ih | forgetClause t ih | permute _ _ t ih=>
    have fit:=room; simp only [footprint] at fit
    simp only [emitReport,next,Work.nodes,Nat.succ_mul]
    apply Nat.add_le_add (ih _ _ (by omega))
    apply (fee_le (by omega)).trans (Nat.le_add_right ..)

end PhysicalPnp.IncidenceBag.Formula.Setup
