import PhysicalPnp.SingleRailCoverMovesProjection

/-! Canonical lifts of integral source weights at arbitrary integer scale.
For a nonnegative scale every lifted wire remains between zero and that
scale whenever the participating source weights have those bounds. -/
namespace PhysicalPnp.SingleRailCoverMoves
open SharingCircle (Order Triple rot)
open WiringTripleRouting
open WiringSingleRail (port copies parts)
open private cycle_sum from PhysicalPnp.WiringTripleRoutingInteger
open private neighbor destination from PhysicalPnp.WiringSingleRail

private def routedAt (F : List (Triple V)) (q : ℤ) (x : V→ℤ) : Place F.length→ℤ
  | .inr o=>x (name F o)
  | .inl (o,_,t)=>if t=0 then x (name F o) else if t=1 then q-x (name F o) else 0

def routeLift (F : List (Triple V)) (q : ℤ) (x : V→ℤ) := routedAt F q x ∘ (number F.length).symm

private theorem routedRow [DecidableEq V] (F : List (Triple V)) (q : ℤ) (x : V→ℤ) (ok : Rows F q x)
    (s : Place F.length) :
    let f:=next (name F)
    routedAt F q x (column f 0 s)+routedAt F q x (column f 1 s)+routedAt F q x (column f 2 s)=q := by
  dsimp only
  rcases s with ⟨o,a,k⟩|⟨i,r⟩
  · let f:=next (name F)
    let g (t : Color):=routedAt F q x (if t=0 then primary f o a k else aux o a t)
    change g (0-(a+k))+g (1-(a+k))+g (2-(a+k))=q
    rw [cycle_sum]
    have h : routedAt F q x (primary f o a k)=x (name F o) := by
      fin_cases k <;> simp [primary,anchor,strand,routedAt,f]
    change routedAt F q x (primary f o a k)+(q-x (name F o))+0=q
    rw [h];omega
  · let g (t : Color):=x (pick (F.get i) t)
    change g (0-r)+g (1-r)+g (2-r)=q
    rw [cycle_sum];exact ok _ (List.get_mem _ _)

theorem routeLift_correct [DecidableEq V] (F : List (Triple V)) (q : ℤ) (x : V→ℤ)
    (ok : Rows F q x) : Scaled (rail F) (copy F) q (routeLift F q x) := by
  intro i
  obtain ⟨s,rfl⟩:=((column (next (name F)) 0).trans (number F.length)).surjective i
  simpa only [Equiv.trans_apply,rail,copy,compile_eq,endpoint_row,routeLift,Function.comp_apply,
    Equiv.symm_apply_apply] using routedRow F q x ok s

def laneLift (e : Order n) (q : ℤ) (x : Fin n→ℤ) (s : Fin (n*7)) : ℤ :=
  let i:=(parts s).1
  ![0,q,0,0,q-x i,x i,x (e i)] (parts s).2

@[simp] theorem laneLift_at (e : Order n) (q : ℤ) (x : Fin n→ℤ) (i : Fin n) (l : Fin 7) :
    laneLift e q x (port i l)=(![0,q,0,0,q-x i,x i,x (e i)] : Fin 7→ℤ) l := by simp [laneLift]

theorem laneLift_correct (e p : Order n) (q : ℤ) (x : Fin n→ℤ) (ok : Scaled e p q x) :
    Scaled (rot _) (copies e p) q (laneLift e q x) := by
  intro s
  obtain ⟨⟨i,l⟩,rfl⟩:=(finProdFinEquiv (m:=n) (n:=7)).surjective s
  change laneLift e q x (port i l)+laneLift e q x (rot _ (port i l))+
    laneLift e q x (copies e p (port i l))=q
  rw [neighbor,destination,laneLift_at,laneLift_at,laneLift_at]
  fin_cases l
  · change 0+q+0=q;simp
  · change q+0+0=q;simp
  · change 0+0+q=q;simp
  · change 0+(q-x i)+x (e (e.symm i))=q;simp
  · change (q-x i)+x i+0=q;omega
  · exact ok i
  · change x (e i)+0+(q-x (e i))=q;omega

def lift [DecidableEq V] (F : List (Triple V)) (q : ℤ) (x : V→ℤ) : Site F→ℤ :=
  laneLift (rail F) q (routeLift F q x)

theorem lift_correct [DecidableEq V] (F : List (Triple V)) (q : ℤ) (x : V→ℤ) (ok : Rows F q x) :
    Feasible F q (lift F q x) := laneLift_correct _ _ _ _ (routeLift_correct F q x ok)

@[simp] theorem lift_at [DecidableEq V] (F : List (Triple V)) (q : ℤ) (x : V→ℤ) (o : Occ F.length) :
    lift F q x (station F o)=x (name F o) := by
  simp only [lift,station,laneLift_at,routeLift,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem read_lift [DecidableEq V] (F : List (Triple V)) (q : ℤ) (x : V→ℤ) (ok : Rows F q x)
    (o : Occ F.length) : read F (lift F q x) (name F o)=x (name F o) :=
  (read_on F q _ (lift_correct F q x ok) o).trans (lift_at ..)

theorem lift_bounds [DecidableEq V] (F : List (Triple V)) (q : ℤ) (x : V→ℤ) (hq : 0≤q)
    (bounds : ∀v,0≤x v ∧ x v≤q) (s : Site F) : 0≤lift F q x s ∧ lift F q x s≤q := by
  have bound (i : Fin (30*F.length)) : 0≤routeLift F q x i ∧ routeLift F q x i≤q := by
    unfold routeLift Function.comp
    rcases (number _).symm i with ⟨o,a,t⟩|o
    · have h:=bounds (name F o)
      fin_cases t <;> simp [routedAt] <;> omega
    · exact bounds _
  obtain ⟨⟨i,l⟩,rfl⟩:=(finProdFinEquiv (m:=30*F.length) (n:=7)).surjective s
  change 0≤lift F q x (port i l) ∧ lift F q x (port i l)≤q
  rw [lift,laneLift_at]
  have here:=bound i
  have there:=bound (rail F i)
  fin_cases l <;> dsimp <;> omega

end PhysicalPnp.SingleRailCoverMoves
