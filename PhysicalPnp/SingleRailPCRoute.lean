import PhysicalPnp.SingleRailPCGates
import PhysicalPnp.SingleRailSAT

/-! Both permutation routings preserve each affine equation defect. An
installed row has defect zero or the defect of an original ternary row.
The lifting uses only copies, complements, and constants. -/
namespace PhysicalPnp.SingleRailPC

open SharingCircle (Triple Order rot)
open TernaryGridPC (Poly)
open WiringTripleRouting
open WiringSingleRail (parts port copies)
open private cycle_sum from PhysicalPnp.WiringTripleRoutingInteger
open private neighbor destination from PhysicalPnp.WiringSingleRail

def routedAt (F : List (Triple V)) (x : V → Wire I) : Place F.length → Wire I
  | .inr o => x (name F o)
  | .inl (o,_,t) => if t=0 then x (name F o) else if t=1 then .inv (x (name F o)) else .bit false

def routed (F : List (Triple V)) (x : V → Wire I) (j : Fin (30*F.length)) :=
  routedAt F x ((number F.length).symm j)

theorem routed_width (F : List (Triple V)) (x : V → Wire I) (bound : ∀v,(x v).width≤w)
    (j : Fin (30*F.length)) : (routed F x j).width≤w := by
  unfold routed
  rcases (number F.length).symm j with ⟨o,c,t⟩ | o
  · fin_cases t <;> first | exact bound _ | exact Nat.zero_le _
  · exact bound _

private theorem routed_value (F : List (Triple V)) (x : V → Wire I) (j : Fin (30*F.length)) :
    (routed F x j).val = integerLift F (fun v=>(x v).val) j := by
  unfold routed integerLift Function.comp
  rcases (number F.length).symm j with ⟨o,c,t⟩ | o
  · fin_cases t <;> rfl
  · rfl

private theorem old_row [DecidableEq V] (F : List (Triple V)) (x : V → Poly I)
    {P : Poly I → Prop} (zero : P 0) (rows : ∀ r∈F, P (defect x r)) (s : Place F.length) :
    let q := next (name F)
    P (integerAt F x (column q 0 s)+integerAt F x (column q 1 s)+integerAt F x (column q 2 s)-1) := by
  dsimp only
  rcases s with ⟨o,a,k⟩|⟨i,r⟩
  · let q := next (name F)
    let g (t : Color) := integerAt F x (if t=0 then primary q o a k else aux o a t)
    change P (g (0-(a+k))+g (1-(a+k))+g (2-(a+k))-1)
    rw [cycle_sum]
    have val : integerAt F x (primary q o a k)=x (name F o) := by
      fin_cases k <;> simp [primary,anchor,strand,integerAt,q]
    change P (integerAt F x (primary q o a k)+(1-x (name F o))+0-1)
    simpa only [val,add_sub_cancel,add_zero,sub_self] using zero
  · let g (c : Color) := x (pick (F.get i) c)
    change P (g (0-r)+g (1-r)+g (2-r)-1)
    rw [cycle_sum]
    exact rows _ (List.get_mem _ _)

def cycleRow (e p : Order n) (i : Fin n) : Triple (Fin n) := ⟨i,e i,p i⟩

theorem routed_rows [DecidableEq V] (F : List (Triple V)) (x : V → Wire I)
    {P : Poly I → Prop} (zero : P 0) (rows : ∀r∈F,P (defect (fun v=>(x v).val) r))
    (i : Fin (30*F.length)) :
    P (defect (fun v=>(routed F x v).val) (cycleRow (rail F) (copy F) i)) := by
  obtain ⟨s,rfl⟩ := ((column (next (name F)) 0).trans (number F.length)).surjective i
  simpa only [defect,cycleRow,routed_value,Equiv.trans_apply,rail,copy,compile_eq,endpoint_row,
    integerLift,Function.comp_apply,Equiv.symm_apply_apply] using old_row F _ zero rows s

def installed (e : Order n) (x : Fin n → Wire I) (s : Fin (n*7)) : Wire I :=
  let i := (parts s).1
  ![.bit false,.bit true,.bit false,.bit false,.inv (x i),x i,x (e i)] (parts s).2

theorem installed_width (e : Order n) (x : Fin n → Wire I) (bound : ∀i,(x i).width≤w)
    (s : Fin (n*7)) : (installed e x s).width≤w := by
  obtain ⟨⟨i,l⟩,rfl⟩ := (finProdFinEquiv (m:=n) (n:=7)).surjective s
  change (installed e x (port i l)).width ≤ w
  simp only [installed,WiringSingleRail.parts_port]
  fin_cases l <;> first | exact bound _ | exact Nat.zero_le _

private theorem value_at (e : Order n) (x : Fin n → Wire I) (i : Fin n) (l : Fin 7) :
    (installed e x (port i l)).val =
      (![0,1,0,0,1-(x i).val,(x i).val,(x (e i)).val] : Fin 7 → Poly I) l := by
  simp only [installed,WiringSingleRail.parts_port]
  fin_cases l <;> rfl

theorem installed_rows (e p : Order n) (x : Fin n → Wire I) {P : Poly I → Prop}
    (zero : P 0) (rows : ∀i,P (defect (fun v=>(x v).val) (cycleRow e p i)))
    (j : Fin (n*7)) :
    P (defect (fun v=>(installed e x v).val) (cycleRow (rot _) (copies e p) j)) := by
  obtain ⟨⟨i,l⟩,rfl⟩ := (finProdFinEquiv (m:=n) (n:=7)).surjective j
  change P ((installed e x (port i l)).val+(installed e x (rot _ (port i l))).val+
    (installed e x (copies e p (port i l))).val-1)
  rw [neighbor,destination,value_at,value_at,value_at]
  fin_cases l
  · change P (0+1+0-1); simpa only [zero_add,add_zero,sub_self] using zero
  · change P (1+0+0-1); simpa only [add_zero,sub_self] using zero
  · change P (0+0+1-1); simpa only [zero_add,sub_self] using zero
  · change P (0+(1-(x i).val)+(x (e (e.symm i))).val-1)
    simpa only [zero_add,Equiv.apply_symm_apply,sub_add_cancel,sub_self] using zero
  · change P ((1-(x i).val)+(x i).val+0-1); simpa only [sub_add_cancel,add_zero,sub_self] using zero
  · exact rows i
  · change P ((x (e i)).val+0+(1-(x (e i)).val)-1)
    simpa only [add_zero,add_sub_cancel,sub_self] using zero

def expanded (x : Fin n → Wire I) (z : SharingCircle.Site n) : Wire I :=
  match z.2.val with | 0 | 1 => x z.1 | 2 => .inv (x z.1) | _ => .bit false

theorem expanded_width (x : Fin n → Wire I) (width : ∀i,(x i).width≤w)
    (z : SharingCircle.Site n) : (expanded x z).width ≤ w := by
  rcases z with ⟨i,l⟩
  fin_cases l <;> first | exact width _ | exact Nat.zero_le _

theorem expanded_rows (e p : Order n) (x : Fin n → Wire I) {P : Poly I → Prop}
    (zero : P 0) (rows : ∀i,P (defect (fun v=>(x v).val) (cycleRow e p i)))
    (j : SharingCircle.Junction n) :
    P (defect (fun v=>(expanded x v).val) (SharingCircle.triple e p j)) := by
  obtain ⟨i,l⟩:=j
  fin_cases l
  · exact rows i
  all_goals
    change P ((x i).val+(1-(x i).val)+0-1)
    simpa only [add_sub_cancel,add_zero,sub_self] using zero

end PhysicalPnp.SingleRailPC
