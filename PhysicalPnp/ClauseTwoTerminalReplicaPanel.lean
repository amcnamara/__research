import PhysicalPnp.ClauseSyndromeReplicaFeasible
import PhysicalPnp.ClauseTwoTerminalMultiplicityWords

/-! Replication repeats the actual public four-address contact records. Every
copy shares the original junctions, source and sink. The scalar reading on
the emitted binary file counts words of four real pin values per contact. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaFiles

open ClauseSyndrome
open scoped symmDiff

def replicate (P : Public) (k : ℕ) : Public :=
  {P with switches:=(List.replicate k P.switches).flatten}

@[simp] theorem board (P : Public) (k : ℕ) : (replicate P k).board=Replica.copies P.board k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change (P.switches++(List.replicate k P.switches).flatten).map Contact.sensor=_
    rw [List.map_append]
    exact congrArg (fun ts : List (Cell P.width)=>P.board++ts) ih

@[simp] theorem target (P : Public) (k : ℕ) : (replicate P k).target=P.target := rfl

@[simp] theorem slots (P : Public) (k : ℕ) : (replicate P k).switches.length=k*P.switches.length := by
  have e:=congrArg List.length (board P k)
  simpa only [Public.board,List.length_map,Replica.copies_length] using e

theorem proper (P : Public) (k : ℕ) (ok : P.proper=true) : (replicate P k).proper=true := by
  simp only [Public.proper,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  refine ⟨ok.1,?_⟩
  intro c h
  obtain ⟨cs,mem,inside⟩:=List.mem_flatten.mp h
  exact ok.2 c ((List.eq_of_mem_replicate mem) ▸ inside)

def volume (w : Word) : ℕ := match Codec.parse w with
  | none=>0
  | some P=>Replica.count P.board P.target

theorem common_volume (P : Public) : Nat.card (Multiplicity.Words P)=volume (Codec.encode P) := by
  rw [←Nat.card_congr (Multiplicity.rowsEquiv P),Replica.card]
  simp [volume,Codec.roundtrip]

@[simp] theorem volume_copy (P : Public) (k : ℕ) :
    volume (Codec.encode (replicate P k))=Replica.count (Replica.copies P.board k) P.target := by
  simp [volume,Codec.roundtrip]

theorem volume_positive (P : Public) (k : ℕ) (room : 2≤k) (connected : P.target∈span (columns P.board)) :
    0<volume (Codec.encode (replicate P k)) := by
  rw [volume_copy,Replica.positive]
  exact Replica.feasible P.board P.target k room connected

theorem common_copy (P : Public) (k : ℕ) (room : 2≤k) (connected : P.target∈span (columns P.board)) :
    ∃zs,Pins.Common (replicate P k) zs := by
  rw [Pins.compatible,board,target]
  exact Replica.feasible P.board P.target k room connected

theorem reply_bound (cs : List (Cell r)) (t : Signal r) : Replica.count cs t≤3^cs.length := by
  induction cs generalizing t with
  | nil=>by_cases e : t=∅ <;> simp [Replica.count,e]
  | cons c cs ih=>
    have left:=ih (c.left ∆ t)
    have right:=ih (c.right ∆ t)
    have off:=ih t
    simp only [Replica.count,List.length_cons,pow_succ]; omega

end PhysicalPnp.ClauseTwoTerminal.ReplicaFiles
