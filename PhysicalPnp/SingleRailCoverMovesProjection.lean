import PhysicalPnp.WiringSingleRailStates
import PhysicalPnp.WiringTripleRoutingInteger
import PhysicalPnp.WiringTripleRoutingModels

/-! Read named weights from every feasible setting of the scaled single-rail
compiler. Cancellation works in an arbitrary additive commutative group,
including signed integers and matrices with noncommuting products. -/
namespace PhysicalPnp.SingleRailCoverMoves
open SharingCircle (Order Triple rot)
open WiringTripleRouting
open WiringSingleRail (port copies)
open private inside destination route lanes from PhysicalPnp.WiringSingleRail
open private cycle_sum from PhysicalPnp.WiringTripleRoutingInteger

abbrev Site (F : List (Triple V)) := Fin ((30*F.length)*7)

variable {A : Type*} [AddCommGroup A]

def Scaled (e p : Order n) (q : A) (x : Fin n→A) : Prop :=
  ∀i,x i+x (e i)+x (p i)=q

def Rows (F : List (Triple V)) (q : A) (x : V→A) : Prop :=
  ∀ t∈F,x t.a+x t.b+x t.c=q

def Feasible [DecidableEq V] (F : List (Triple V)) (q : A) (z : Site F→A) : Prop :=
  Scaled (rot _) (copies (rail F) (copy F)) q z

def laneData (z : Fin (n*7)→A) (i : Fin n) := z (port i 5)

theorem neighbor_data (e p : Order n) (q : A) (z : Fin (n*7)→A)
    (ok : Scaled (rot _) (copies e p) q z) (i : Fin n) :
    z (port (e.symm i) 6)=laneData z i := by
  have fixed (a b : WiringSingleRail.Lane) (adj : a.val+1=b.val) :
      z (port i a)+z (port i b)+z (port (route e p (lanes a) i) (lanes a))=q := by
    simpa only [inside i a b adj,destination] using ok (port i a)
  have h0 : z (port i 0)+z (port i 1)+z (port i 3)=q := fixed 0 1 rfl
  have h1 : z (port i 1)+z (port i 2)+z (port i 0)=q := fixed 1 2 rfl
  have h3 : z (port i 3)+z (port i 4)+z (port (e.symm i) 6)=q := fixed 3 4 rfl
  have h4 : z (port i 4)+z (port i 5)+z (port i 2)=q := fixed 4 5 rfl
  have lanes23 : z (port i 3)=z (port i 2) := by
    apply add_left_cancel (a:=z (port i 0)+z (port i 1))
    exact h0.trans (by simpa only [add_comm,add_left_comm,add_assoc] using h1.symm)
  apply add_left_cancel (a:=z (port i 3)+z (port i 4))
  exact h3.trans (by simpa only [lanes23,laneData,add_comm,add_left_comm,add_assoc] using h4.symm)

theorem laneData_correct (e p : Order n) (q : A) (z : Fin (n*7)→A)
    (ok : Scaled (rot _) (copies e p) q z) : Scaled e p q (laneData z) := by
  intro i
  have row:=ok (port i 5)
  rw [inside i 5 6 rfl,destination] at row
  have relay:=neighbor_data e p q z ok (e i)
  rw [Equiv.symm_apply_apply] at relay
  change laneData z i+z (port i 6)+laneData z (p i)=q at row
  rwa [relay] at row

private def columnRows (f : Equiv.Perm (Occ m)) (q : A) (y : Place m→A) : Prop :=
  ∀s,y (column f 0 s)+y (column f 1 s)+y (column f 2 s)=q

private theorem getColumns [DecidableEq V] (F : List (Triple V)) (q : A)
    (y : Fin (30*F.length)→A) (ok : Scaled (rail F) (copy F) q y) :
    columnRows (next (name F)) q (y ∘ number F.length) := by
  intro s
  simpa only [Function.comp_apply,rail,copy,compile_eq,endpoint_row] using
    ok (number _ (column (next (name F)) 0 s))

private theorem tied (f : Equiv.Perm (Occ m)) (q : A) (y : Place m→A) (h : columnRows f q y)
    (o : Occ m) (a : Color) :
    y (strand o a)=y (anchor o) ∧ y (strand (f o) a)=y (anchor o) := by
  have localRow (k : Color) : y (primary f o a k)+y (aux o a 1)+y (aux o a 2)=q := by
    let g (t : Color):=y (if t=0 then primary f o a k else aux o a t)
    have line : g (0-(a+k))+g (1-(a+k))+g (2-(a+k))=q := h (link o a k)
    rwa [cycle_sum] at line
  have a0 : y (anchor o)+y (aux o a 1)+y (aux o a 2)=q := localRow 0
  have a1 : y (strand o a)+y (aux o a 1)+y (aux o a 2)=q := localRow 1
  have a2 : y (strand (f o) a)+y (aux o a 1)+y (aux o a 2)=q := localRow 2
  exact ⟨add_right_cancel (add_right_cancel (a1.trans a0.symm)),
    add_right_cancel (add_right_cancel (a2.trans a0.symm))⟩

/-- The concrete station at lane five of this numbered occurrence anchor. -/
def station (F : List (Triple V)) (o : Occ F.length) : Site F := port (number F.length (anchor o)) 5

theorem station_injective (F : List (Triple V)) : Function.Injective (station F) := by
  intro a b h
  have pair : (number F.length (anchor a),(5 : Fin 7))=(number F.length (anchor b),5) :=
    finProdFinEquiv.injective h
  exact Sum.inr.inj ((number F.length).injective (congrArg Prod.fst pair))

def read [DecidableEq V] (F : List (Triple V)) (z : Site F→A) (v : V) : A :=
  ((occurrences F.length).find? (fun o=>decide (name F o=v))).elim 0 (fun o=>z (station F o))

theorem read_on [DecidableEq V] (F : List (Triple V)) (q : A) (z : Site F→A) (ok : Feasible F q z)
    (o : Occ F.length) : read F z (name F o)=z (station F o) := by
  let y:=laneData z ∘ number F.length
  have cols:=getColumns F q _ (laneData_correct _ _ q z ok)
  have both (u : Occ F.length) := tied _ q y cols u 0
  have along (u) : z (station F (next (name F) u))=z (station F u) :=
    ((both _).1).symm.trans (both u).2
  unfold read
  cases h:(occurrences F.length).find? (fun u=>decide (name F u=name F o)) with
  | none => exact False.elim (List.find?_eq_none.mp h o (occurs _) (by simp))
  | some u =>
    exact constant (name F) (fun u=>z (station F u)) along u o
      (of_decide_eq_true (List.find?_some (p:=fun u=>decide (name F u=name F o)) h))

theorem read_strand [DecidableEq V] (F : List (Triple V)) (q : A) (z : Site F→A) (ok : Feasible F q z)
    (o : Occ F.length) (c : Color) :
    read F z (name F o)=laneData z (number F.length (strand o c)) := by
  rw [read_on F q z ok o]
  exact (tied _ q _ (getColumns F q _ (laneData_correct _ _ q z ok)) o c).1.symm

theorem read_rows [DecidableEq V] (F : List (Triple V)) (q : A) (z : Site F→A) (ok : Feasible F q z) :
    Rows F q (read F z) := by
  intro t ht
  obtain ⟨i,rfl⟩:=List.mem_iff_get.mp ht
  have cols:=getColumns F q _ (laneData_correct _ _ q z ok) (original i 0)
  change read F z (name F (i,0))+read F z (name F (i,1))+read F z (name F (i,2))=q
  rw [read_strand F q z ok (i,0) 0,read_strand F q z ok (i,1) 1,read_strand F q z ok (i,2) 2]
  exact cols

end PhysicalPnp.SingleRailCoverMoves
