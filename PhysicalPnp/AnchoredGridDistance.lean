import PhysicalPnp.GridWitnessOrder
import Mathlib.Data.Nat.Dist

/-! In every numbering of a square grid there is an edge whose endpoints
are far apart on the tape. This proof only uses the length of an explicit
horizontal-then-vertical grid path between the first and last positions. -/
namespace PhysicalPnp.AnchoredGrid

open GridWitnessOrder (Site Next Adj)
abbrev Order (m : ℕ) := Fin (m*m) ≃ Site m

private theorem line (f : Fin m→ℕ) (B : ℕ)
    (localStep : ∀i j,Next i j → Nat.dist (f i) (f j)≤B) (i j : Fin m) :
    Nat.dist (f i) (f j)≤(m-1)*B := by
  have up (a : Fin m) (d : ℕ) (h : a.val+d<m) :
      Nat.dist (f a) (f ⟨a.val+d,h⟩)≤d*B:=by
    induction d with
    | zero=>simp
    | succ d ih=>
      let p : Fin m:=⟨a.val+d,by omega⟩
      let q : Fin m:=⟨a.val+(d+1),h⟩
      have one:=localStep p q (Or.inl rfl)
      exact (Nat.dist.triangle_inequality (f a) (f p) (f q)).trans
        ((Nat.add_le_add (ih (by omega)) one).trans_eq (Nat.succ_mul d B).symm)
  have forward (a b : Fin m) (h : a≤b) : Nat.dist (f a) (f b)≤(m-1)*B:=by
    let d:=b.val-a.val
    have val : a.val+d=b.val:=by dsimp [d];omega
    have room : a.val+d<m:=val ▸ b.isLt
    have eq : (⟨a.val+d,room⟩ : Fin m)=b:=Fin.ext val
    rw [←eq];exact (up a d room).trans (Nat.mul_le_mul_right _ (by dsimp [d];omega))
  rcases le_total i j with h|h
  · exact forward i j h
  · rw [Nat.dist_comm];exact forward j i h

/-- A lower bound of ceil((m+1)/2) for a single edge span. -/
theorem long_edge (o : Order m) (hm : 2≤m) :
    ∃i j : Fin (m*m), i<j ∧ Adj (o i) (o j) ∧ m+1≤2*(j.val-i.val) := by
  by_contra none
  have denied (a b : Fin (m*m)) (lt : a<b) (edge : Adj (o a) (o b)) :
      2*(b.val-a.val)≤m:=by
    apply Nat.le_of_not_gt;intro gap;exact none ⟨a,b,lt,edge,gap⟩
  let label (p : Site m):=(o.symm p).val
  have small (a b : Site m) (e : Adj a b) : Nat.dist (label a) (label b)≤m/2:=by
    rcases lt_trichotomy (o.symm a) (o.symm b) with lt|eq|gt
    · have h:=denied _ _ lt (by simpa using e)
      rw [Nat.dist_eq_sub_of_le lt.le];omega
    · have h:a=b:=o.symm.injective eq;subst b;simp
    · have h:=denied _ _ gt (by simpa using GridWitnessOrder.adj_symm e)
      rw [Nat.dist_eq_sub_of_le_right gt.le];omega
  have diameter (a b : Site m) : Nat.dist (label a) (label b)≤(m-1)*(2*(m/2)):=by
    let c:Site m:=(a.1,b.2)
    have row:=line (fun j=>label (a.1,j)) (m/2) (fun u v h=>small _ _ (Or.inl ⟨rfl,h⟩)) a.2 b.2
    have col:=line (fun i=>label (i,b.2)) (m/2) (fun u v h=>small _ _ (Or.inr ⟨rfl,h⟩)) a.1 b.1
    exact (Nat.dist.triangle_inequality (label a) (label c) (label b)).trans
      ((Nat.add_le_add row col).trans_eq (by ring))
  have nz : 0<m*m:=Nat.mul_pos (by omega) (by omega)
  let a : Fin (m*m):=⟨0,nz⟩
  let b : Fin (m*m):=⟨m*m-1,by omega⟩
  have extremes:=diameter (o a) (o b)
  simp only [label,Equiv.symm_apply_apply,a,b,Nat.dist,zero_tsub,Nat.sub_zero,zero_add] at extremes
  have cap:2*(m/2)≤m:=by omega
  have smallCost:=extremes.trans (Nat.mul_le_mul_left (m-1) cap)
  rw [Nat.sub_mul,Nat.one_mul] at smallCost
  have sq : m≤m*m:=by simpa using Nat.mul_le_mul_left m (show 1≤m by omega)
  omega

end PhysicalPnp.AnchoredGrid
