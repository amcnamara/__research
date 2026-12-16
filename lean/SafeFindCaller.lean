import SafeFindHandoff
import SafeFindBitMachine
import SafeFindTrials

/-! Neither a semantic oracle nor a unit-cost operation on whole
vectors appears below. The clock is in individual stack transitions.
The interface is the self-delimiting encoding of a signed CNF. -/
namespace SafeFind.Stacks
open Print

def Returns (c : Cmd) (n : Bound) (p : Source) (a : Answer) :=
  machine c n (serialize p)=([],serialize a,[],[])

theorem compiledSearch (S D : Schedule) (cs : Prog S) (cd : Prog D)
    (hd : Limited (fun n => 2^D n)) (pos : ∀ n, 0<S n)
    (c : Machine.Table) (clock : Bound) :
    ∃ program : Cmd, ∃ n : Bound,
      (∀ bits, (machine program n bits).1 ∈ control program) ∧
      (∀ p, ∃ a, Returns program n p a ∧ Checked p a) ∧
      (∀ p, (¬∃ w, Good p w) → Returns program n p []) ∧
      (Service S D deliver c clock → ∀ p, (∃ w, Good p w) →
        ∃ w, Good p w ∧ Returns program n p [w]) := by
  obtain ⟨solver,fee,_,plan,_,checked,no,yes⟩ := fromSigned S D cs cd hd pos c clock
  obtain ⟨program,n,same⟩ := compile (f:=solver) ⟨fee,plan⟩
  refine ⟨program,n,control_closed program n,fun p => ⟨_,same _,checked p⟩,?_,?_⟩
  · intro p none
    rw [←no p none]
    exact same _
  · intro service p hit
    obtain ⟨w,hw,good⟩ := yes service p hit
    have bound := (checked p).1
    have e : solver p=[w] := by
      cases hv : solver p with
      | nil => simp [hv] at hw
      | cons v u =>
        rw [hv,List.length_cons] at bound
        have eq : u=[] := List.length_eq_zero_iff.mp (by omega)
        rw [eq] at hv ⊢
        rw [List.mem_singleton.mp (hv ▸ hw : w ∈ [v])]
    exact ⟨_,good,e ▸ (show Returns program n p (solver p) from same p)⟩

#print axioms compiledSearch
end SafeFind.Stacks
