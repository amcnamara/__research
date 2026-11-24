import PhysicalPnp.IncidenceBagFormulaFootprint
import PhysicalPnp.IncidenceBagWorkTable

/-! Executable chart traversal with eager name/partial-clause vectors. The
stored forward permutation is inverted by scanning its entries, rather than
calling the noncomputable inverse of a supplied mathematical equivalence. -/
namespace PhysicalPnp.IncidenceBag.Formula.Setup

open Std.Sat
open Work (Term Order Job)

def slots : Term v c → ℕ
  | .leaf=>0
  | .newVar t | .newClause t | .literal _ _ _ t | .forgetClause t | .permute _ _ t=>slots t
  | .forgetVar t=>slots t+1
  | .join l r=>slots l+slots r

theorem slots_eq (t : Term v c) : slots t=count (Work.tree t) := by induction t <;> simp_all [slots,count,Work.tree]

/-- Source records including space for direct/inverse slot-table scans. -/
def footprint {v c : ℕ} (t : Term v c) : ℕ :=
  (v+c+1) + match t with
    | .leaf=>0
    | .newVar s | .newClause s | .literal _ _ _ s | .forgetVar s | .forgetClause s | .permute _ _ s=>footprint s
    | .join l r=>footprint l+footprint r

theorem nodes_fit (t : Term v c) : nodes (Work.tree t) ≤ footprint t := by
  induction t <;> simp only [nodes,Work.tree,footprint] <;> omega

def inverseSlot (o : Order n) (j : Fin n) : Fin n :=
  let i:=o.slots.toList.idxOf j
  ⟨i,by
    obtain ⟨u,atU⟩:=o.valid.surjective j
    have mem:j∈o.slots.toList:=by rw [←atU]; simp [Vector.get]
    simpa [i] using List.idxOf_lt_length_iff.mpr mem⟩

theorem inverse_correct (o : Order n) (j : Fin n) : inverseSlot o j=o.equiv.symm j := by
  apply o.equiv.injective
  rw [o.equiv.apply_symm_apply]
  change o.slots.get (inverseSlot o j)=j
  have room : o.slots.toList.idxOf j < n := (inverseSlot o j).isLt
  simpa only [inverseSlot,Vector.get,List.get_eq_getElem,Vector.getElem_toList] using
    (List.idxOf_get (a:=j) (l:=o.slots.toList) (by simpa only [Vector.length_toList] using room))

structure Material (c : ℕ) where
  closed : CNF ℕ
  boxes : Vector (CNF.Clause ℕ) c

def Material.view (s : Material c) : Fragment ℕ c := ⟨s.closed,s.boxes.get⟩

private def box {n : ℕ} (f : Fin n→A) : Vector A n:=Vector.ofFn f

@[simp] private theorem box_get (f : Fin n→A) : (box f).get=f := by
  funext i; simp [box,Vector.get]

/-- `key` is an indexed read of the single supplied name array in the raw
checker. `base` starts the consecutive interval of fresh names in this subtree. -/
def emit (key : ℕ→ℕ) {v c : ℕ} (t : Term v c) (live : Vector ℕ v) (base : ℕ) : Material c :=
  match t with
  | .leaf=>⟨[],box Fin.elim0⟩
  | .newVar s=>emit key s (box (Fin.tail live.get)) base
  | .newClause s=>
    let prev:=emit key s live base
    ⟨prev.closed,box (Fin.cons [] prev.boxes.get)⟩
  | .literal i j sign s=>
    let prev:=emit key s live base
    ⟨prev.closed,box (Function.update prev.boxes.get j ((live.get i,sign)::prev.boxes.get j))⟩
  | .forgetVar s=>emit key s (box (Fin.cons (key (base+slots s)) live.get)) base
  | .forgetClause s=>
    let prev:=emit key s live base
    ⟨prev.boxes.get 0::prev.closed,box (Fin.tail prev.boxes.get)⟩
  | .join l r=>
    let lhs:=emit key l live base
    let rhs:=emit key r live (base+slots l)
    ⟨lhs.closed++rhs.closed,box (fun j=>lhs.boxes.get j++rhs.boxes.get j)⟩
  | .permute σ τ s=>
    let prev:=emit key s (box (live.get ∘ inverseSlot σ)) base
    ⟨prev.closed,box (prev.boxes.get ∘ τ.slots.get)⟩

private def freshName (key : ℕ→ℕ) (base : ℕ) (t : Tree v c) (h : Hidden t) := key (base+(index t h).val)

private theorem own (key : ℕ→ℕ) (n : ℕ) (t : Tree (v+1) c) :
    freshName key n (.forgetVar t) none=key (n+count t) := by
  change key (n+((finSuccEquivLast (n:=count t)).symm none).val)=_
  rw [finSuccEquivLast_symm_none]; rfl

private theorem lower (key : ℕ→ℕ) (n : ℕ) (t : Tree (v+1) c) :
    freshName key n (.forgetVar t) ∘ some=freshName key n t := by
  funext i
  change key (n+((finSuccEquivLast (n:=count t)).symm (some ((index t) i))).val)=_
  rw [finSuccEquivLast_symm_some]; rfl

private theorem leftName (key : ℕ→ℕ) (n : ℕ) (l r : Tree v c) :
    freshName key n (.join l r) ∘ Sum.inl=freshName key n l := rfl

private theorem rightName (key : ℕ→ℕ) (n : ℕ) (l r : Tree v c) :
    freshName key n (.join l r) ∘ Sum.inr=freshName key (n+count l) r := by
  funext i
  change key (n+(count l+((index r) i).val))=key ((n+count l)+((index r) i).val)
  rw [Nat.add_assoc]

theorem emit_exact (key : ℕ→ℕ) (t : Term v c) (live : Vector ℕ v) (base : ℕ) :
    (emit key t live base).view=fragment (Work.tree t) live.get (freshName key base (Work.tree t)) := by
  induction t generalizing base with
  | leaf=>simp [emit,Work.tree,Material.view,fragment]
  | newVar t ih=>simpa [emit,Work.tree,fragment,freshName,index] using ih (box (Fin.tail live.get)) base
  | newClause t ih=>
    have old:=ih live base
    simp only [emit,Work.tree,fragment,Material.view,box_get]
    simp only [Material.view] at old
    have h:=congrArg Fragment.closed old
    have b:=congrArg Fragment.active old
    change (emit key t live base).closed=_ at h
    change (emit key t live base).boxes.get=_ at b
    rw [h,b]; rfl
  | literal i j sign t ih=>
    have old:=ih live base
    simp only [emit,Work.tree,fragment,Material.view,box_get]
    have h:=congrArg Fragment.closed old
    have b:=congrArg Fragment.active old
    change (emit key t live base).closed=_ at h
    change (emit key t live base).boxes.get=_ at b
    rw [h,b]; rfl
  | forgetVar t ih=>
    have e := ih (box (Fin.cons (key (base+slots t)) live.get)) base
    simpa only [emit,Work.tree,fragment,box_get,slots_eq,own,lower] using e
  | forgetClause t ih=>
    have old:=ih live base
    have h:=congrArg Fragment.closed old
    have b:=congrArg Fragment.active old
    change (emit key t live base).closed=_ at h
    change (emit key t live base).boxes.get=_ at b
    simp only [emit,Work.tree,fragment,Material.view,box_get]
    rw [h,b]; rfl
  | join l r il ir=>
    have lh:=il live base
    have rh:=ir live (base+slots l)
    have lc:=congrArg Fragment.closed lh
    have lo:=congrArg Fragment.active lh
    have rc:=congrArg Fragment.closed rh
    have ro:=congrArg Fragment.active rh
    dsimp only [Material.view] at lc lo rc ro
    simp only [emit,Work.tree,fragment,Material.view,box_get,lc,lo,rc,ro]
    rw [leftName,rightName,slots_eq]
  | permute σ τ t ih=>
    have old:=ih (box (live.get∘inverseSlot σ)) base
    have h:=congrArg Fragment.closed old
    have b:=congrArg Fragment.active old
    dsimp only [Material.view] at h b
    simp only [emit,Work.tree,fragment,Material.view,box_get,h,b]
    have eq : inverseSlot σ=σ.equiv.symm := funext (inverse_correct σ)
    simp only [box_get,eq]
    rfl

/-- These local counts bound all array entries produced or inspected at a
node, including a linear pass to compute each required subtree size. Each
slot lookup of an inverse order scans at most the full variable table. -/
def localAllowance (S : ℕ) := 50*(S+1)^2

/-- All partial lists together contain exactly the literal occurrences in
the processed subtree. Appending them at a join thus has polynomial cost. -/
theorem emitted_records (key : ℕ→ℕ) (t : Term v c) (live : Vector ℕ v) (base : ℕ) :
    (emit key t live base).closed.length+payload (emit key t live base).view ≤ footprint t := by
  have h:=fragment_size (Work.tree t) live.get (freshName key base (Work.tree t))
  change (emit key t live base).view.closed.length+payload _ ≤ _
  rw [emit_exact,h.1,h.2]
  exact (by have:=counts_le_nodes (Work.tree t); omega : _ ≤ nodes (Work.tree t)) |>.trans (nodes_fit _)

end PhysicalPnp.IncidenceBag.Formula.Setup
