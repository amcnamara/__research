import PhysicalPnp.SingleRailCoverMovesLift
import PhysicalPnp.RingTapeOrbitMathRows
import Mathlib.InformationTheory.Hamming

/-! A changing name must change eight distinct physical stations per
occurrence on the final ring. These stations consist of four routed copies
of the name, each visible on two lanes. Boolean splitting is preserved by
the actual hardware readout. -/
namespace PhysicalPnp.SingleRailCoverMoves
open SharingCircle (Triple Order Reduced rot)
open WiringTripleRouting
open WiringSingleRail (port copies parts)

private def siteCopy (m : ℕ) : Occ m × Option Color↪Place m where
  toFun oc := match oc.2 with | none=>anchor oc.1 | some c=>strand oc.1 c
  inj' := by
    rintro ⟨o,(_|c)⟩ ⟨u,(_|d)⟩ eq_ <;>
      simp [anchor,strand] at eq_ ⊢ <;> tauto

private def laneCopy (e : Order n) : Fin n × Bool↪Fin (n*7) where
  toFun ib := if ib.2 then port (e.symm ib.1) 6 else port ib.1 5
  inj' := by
    rintro ⟨i,(_|_)⟩ ⟨j,(_|_)⟩ eq_
    all_goals
      have cols:=congrArg parts eq_
      simp at cols ⊢ <;> tauto

/-- Disjoint stations indexed by occurrence, routed copy, and lane. -/
def repeatStation [DecidableEq V] (F : List (Triple V)) :
    Occ F.length × (Option Color × Bool) ↪ Site F where
  toFun r := laneCopy (rail F) (number F.length (siteCopy F.length (r.1,r.2.1)),r.2.2)
  inj' := by
    rintro ⟨o,c,b⟩ ⟨u,d,f⟩ eq_
    have h := (laneCopy (rail F)).injective eq_
    obtain ⟨h1,h2⟩:=Prod.mk.inj h
    have h3 := (siteCopy F.length).injective ((number F.length).injective h1)
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj h3
    cases h2;rfl

theorem read_repeat [DecidableEq V] (F : List (Triple V)) (q : ℤ) (z : Site F→ℤ) (ok : Feasible F q z)
    (o : Occ F.length) (c : Option Color) (b : Bool) :
    read F z (name F o)=z (repeatStation F (o,c,b)) := by
  let i:=number F.length (siteCopy F.length (o,c))
  have atFive : read F z (name F o)=laneData z i := by
    cases c with
    | none => exact read_on F q z ok o
    | some a => exact read_strand F q z ok o a
  cases b with
  | false => exact atFive
  | true => exact atFive.trans (neighbor_data (rail F) (copy F) q z ok i).symm

theorem multiplicity [DecidableEq V] (F : List (Triple V)) (v : V) :
    (fiber (name F) v).toFinset.card=(F.flatMap Triple.sites).count v := by
  have nd : (fiber (name F) v).Nodup := (unique_occurrences _).filter _
  rw [List.toFinset_card_of_nodup nd,RingTapeOrbitMath.key_order,List.count_eq_countP,
    List.countP_map,List.countP_eq_length_filter]
  rfl

theorem read_lift_named [DecidableEq V] (F : List (Triple V)) (q : ℤ) (x : V→ℤ) (ok : Rows F q x)
    (v : V) (used : 0<(F.flatMap Triple.sites).count v) : read F (lift F q x) v=x v := by
  have mem:=List.count_pos_iff.mp used
  rw [RingTapeOrbitMath.key_order] at mem
  obtain ⟨o,_,rfl⟩:=List.mem_map.mp mem
  exact read_lift F q x ok o

theorem move_eight [DecidableEq V] (F : List (Triple V)) (q : ℤ) (z w : Site F→ℤ)
    (hz : Feasible F q z) (hw : Feasible F q w) (v : V) (changed : read F z v≠read F w v) :
    8*(F.flatMap Triple.sites).count v≤hammingDist z w := by
  let s:=(fiber (name F) v).toFinset ×ˢ (Finset.univ : Finset (Option Color × Bool))
  have image : s.map (repeatStation F) ⊆ Finset.univ.filter (fun i=>z i≠w i) := by
    intro i hi
    obtain ⟨⟨o,c,b⟩,hin,rfl⟩:=Finset.mem_map.mp hi
    have row : name F o=v := (mem_fiber ..).mp (List.mem_toFinset.mp (Finset.mem_product.mp hin).1)
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [←read_repeat F q z hz o c b,←read_repeat F q w hw o c b,row]
    exact changed
  have result:=Finset.card_le_card image
  simpa only [s,Finset.card_map,Finset.card_product,multiplicity,Finset.card_univ,
    show Fintype.card (Option Color × Bool)=8 by decide,Nat.mul_comm _ 8] using result

theorem move_lower [DecidableEq V] (F : List (Triple V)) (q : ℤ) (z w : Site F→ℤ)
    (hz : Feasible F q z) (hw : Feasible F q w) (v : V) (changed : read F z v≠read F w v) :
    (F.flatMap Triple.sites).count v≤hammingDist z w := by
  have h:=move_eight F q z w hz hw v changed
  omega

/-- The initialization and final settings need no bound on their coordinates. -/
theorem path_read [DecidableEq V] (F : List (Triple V)) (q : ℤ) (v : V)
    (z : Fin (t+1)→Site F→ℤ) (ok : ∀i,Feasible F q (z i))
    (small : ∀i : Fin t,hammingDist (z i.castSucc) (z i.succ)<8*(F.flatMap Triple.sites).count v) :
    read F (z (Fin.last t)) v=read F (z 0) v := by
  have invariant (j : Fin (t+1)) : read F (z j) v=read F (z 0) v := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      apply Eq.trans _ ih
      by_contra h
      exact (Nat.not_le_of_lt (small i)) (move_eight F q _ _ (ok _) (ok _) v (Ne.symm h))
  exact invariant _

def bitRead [DecidableEq V] (F : List (Triple V)) (z : Site F→Bool) : V→Bool :=
  decodeModel F (WiringSingleRail.extract z)

def BitModel [DecidableEq V] (F : List (Triple V)) (z : Site F→Bool) :=
  Reduced (rot _) (copies (rail F) (copy F)) z

theorem bitRead_correct [DecidableEq V] (F : List (Triple V)) (z : Site F→Bool) (ok : BitModel F z) :
    ∀t∈F,t.Holds (bitRead F z) :=
  decodeModel_ok F _ (WiringSingleRail.extract_correct _ _ z ok)

theorem read_add [DecidableEq V] (F : List (Triple V)) (z w : Site F→ℤ) (v : V) :
    read F (fun i=>z i+w i) v=read F z v+read F w v := by
  unfold read
  cases (occurrences F.length).find? (fun o=>decide (name F o=v)) <;> rfl

theorem read_bits [DecidableEq V] (F : List (Triple V)) (z : Site F→Bool) (v : V) :
    read F (fun i=>(z i).toNat) v=((bitRead F z v).toNat:ℤ) := by
  unfold read bitRead decodeModel project
  cases (occurrences F.length).find? (fun o=>decide (name F o=v)) <;> rfl

def Split [DecidableEq V] (F : List (Triple V)) (z : Site F→ℤ) : Prop :=
  ∃a b : Site F→Bool,BitModel F a ∧ BitModel F b ∧ ∀i,(a i).toNat+(b i).toNat=z i

def SourceSplit (F : List (Triple V)) (x : V→ℤ) : Prop :=
  ∃a b : V→Bool,(∀t∈F,t.Holds a) ∧ (∀t∈F,t.Holds b) ∧ ∀v,(a v).toNat+(b v).toNat=x v

theorem split_read [DecidableEq V] (F : List (Triple V)) (z : Site F→ℤ) (h : Split F z) :
    SourceSplit F (read F z) := by
  obtain ⟨a,b,ha,hb,join⟩:=h
  refine ⟨bitRead F a,bitRead F b,bitRead_correct F a ha,bitRead_correct F b hb,?_⟩
  intro v
  rw [←funext join,read_add,read_bits,read_bits]

end PhysicalPnp.SingleRailCoverMoves
