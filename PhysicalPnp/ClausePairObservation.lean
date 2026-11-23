import PhysicalPnp.ClausePairBlindPin
import PhysicalPnp.ClauseOverlapLadderShape

/-! Two matched programs give identical answers to every local one- or
two-site feasibility query, even with the entire ordered incidence available.
A three-site query suffices on this pair. -/

namespace PhysicalPnp.ClausePairObservation

open ClauseLocalAffine (Bits)
open LocalReferenceSpin (Formula)
open Std.Sat (CNF)
open private encoded_shape from PhysicalPnp.ClauseOverlapLadderShape

def signedPin (value : Bool) : Formula 6 := ClausePairBlindPin.pin.map fun c=>
  c.map fun l=>(l.1,if l.1=0 then value else l.2)

theorem signed_eval : ∀(value : Bool) (x : Bits 6),(signedPin value).eval x=(x 0==value) := by decide +kernel

def left : Fin 6→Fin 11 := ![0,1,2,3,4,5]
def right : Fin 6→Fin 11 := ![0,6,7,8,9,10]

def positive : CNF.Clause (Fin 11) := [(1,true),(2,true),(6,true)]
def formula (yes : Bool) : Formula 11 :=
  positive::((signedPin false).relabel left ++ (signedPin (!yes)).relabel right)

theorem accepts (yes : Bool) (x : Bits 11) : (formula yes).eval x=true ↔
    yes=true ∧ x 0=false ∧ (x 1 || x 2 || x 6)=true := by
  simp only [formula,CNF.eval_cons,CNF.eval_append,CNF.eval_relabel,signed_eval,Function.comp_apply]
  change ((positive.eval x && ((x 0==false) && (x 0==(!yes))))=true) ↔ _
  cases yes <;> cases h : x 0 <;> simp [positive,CNF.Clause.eval,h,Bool.or_assoc]

def sample : Bits 11 := fun i=>i==1

theorem decision (yes : Bool) : HistoryCNF.BinarySAT (HistoryCNF.serialize (formula yes)) ↔ yes=true := by
  rw [HistoryCNF.serialize_sat_iff]
  exact ⟨fun ⟨x,h⟩=>((accepts ..).mp h).1,fun h=>⟨sample,(accepts ..).mpr ⟨h,by decide,by decide⟩⟩⟩

theorem constants (yes b : Bool) : (formula yes).eval (fun _=>b)=false := by
  cases yes <;> cases b <;> decide +kernel

theorem shape (yes : Bool) : ClausePairBlindPin.Shape (formula yes) := by
  cases yes <;> constructor <;> decide +kernel

theorem geometry : ClauseOverlapLadder.shape (formula true)=ClauseOverlapLadder.shape (formula false) := by decide +kernel

theorem bit_length : (HistoryCNF.serialize (formula true)).length=(HistoryCNF.serialize (formula false)).length := by
  rw [encoded_shape,encoded_shape,geometry]

theorem count (yes : Bool) : (formula yes).length=13 := by cases yes <;> rfl

def clauseAt (yes : Bool) (k : Fin 13) := (formula yes).get ⟨k.val,(count yes).symm ▸ k.isLt⟩
def signAt (yes : Bool) (k : Fin 13) (j : Fin 3) : Bool :=
  ((clauseAt yes k)[j.val]?).any Prod.snd

/-- One local clause is asked whether these three settings of its listed
sites are jointly allowed. It has no access to other clauses or their pins. -/
def triple (sign y : Bits 3) := (List.finRange 3).any (fun i=>y i==sign i)

theorem actual (yes : Bool) (k : Fin 13) (x : Bits 11) :
    triple (signAt yes k) (fun i=>x (((clauseAt yes k)[i.val]?).map Prod.fst |>.getD 0))=
    (clauseAt yes k).eval x := by
  have mem : clauseAt yes k∈formula yes := List.get_mem _ _
  have len := ((shape yes).2 (clauseAt yes k) mem).2
  unfold triple signAt
  generalize clauseAt yes k=c at len ⊢
  obtain ⟨a,b,d,rfl⟩ : ∃a b d,c=[a,b,d] := by
    cases c with
    | nil => simp at len
    | cons a t => cases t with
      | nil => simp at len
      | cons b t => cases t with
        | nil => simp at len
        | cons d t => cases t with
          | nil => exact ⟨a,b,d,rfl⟩
          | cons e t => simp at len
  rfl

structure Query where
  clause : Fin 13
  first : Fin 3
  second : Fin 3
  firstBit : Bool
  secondBit : Bool

def pair (sign : Bits 3) (i j : Fin 3) (a b : Bool) :=
  (Transmission.assignments 3).any fun y=>y i==a && y j==b && triple sign y

theorem pair_value : ∀(s : Bits 3) (i j : Fin 3) (a b : Bool),
    pair s i j a b=decide (i≠j ∨ a=b) := by decide +kernel

def response (yes : Bool) (q : Query) := pair (signAt yes q.clause) q.first q.second q.firstBit q.secondBit

theorem common : response true=response false := by
  funext q; simp [response,pair_value]

def View := List (List (Fin 11)) × (Query→Bool)
def view (yes : Bool) : View := (ClauseOverlapLadder.shape (formula yes),response yes)

theorem view_eq : view true=view false := Prod.ext geometry common

theorem no_reader (read : View→Bool) : ¬∀ yes,read (view yes)=yes := by
  intro both
  exact Bool.noConfusion (((both true).symm.trans (congrArg read view_eq)).trans (both false))

/-- Arbitrary finite random seeds, with nonnegative integer multiplicities. -/
def success [Fintype Ω] (weight : Ω→ℕ) (read : Ω→View→Bool) (yes : Bool) :=
  ∑ s,if read s (view yes)=yes then weight s else 0

theorem mass [Fintype Ω] (weight : Ω→ℕ) (read : Ω→View→Bool) :
    success weight read true+success weight read false=∑s,weight s := by
  simp only [success,view_eq,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  cases h : read s (view false) <;> simp

theorem half [Fintype Ω] (weight : Ω→ℕ) (read : Ω→View→Bool) :
    2*success weight read true≤∑s,weight s ∨ 2*success weight read false≤∑s,weight s := by
  have h := mass weight read
  omega

/-- Use the row forbidden by the no program at the first right-hand clause. -/
def setting (i : Fin 3) := !(signAt false 7 i)

theorem three_suffice : ∀ yes,triple (signAt yes 7) setting=yes := by decide +kernel

end PhysicalPnp.ClausePairObservation
