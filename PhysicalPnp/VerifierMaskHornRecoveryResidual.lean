import PhysicalPnp.HistoryHornSolver

/-! Fix a set of sites in their original polarity and rename only the surviving
literals. The supplied orientation is the original value represented by an
oriented positive literal. Multiplicities are kept throughout. -/
namespace PhysicalPnp.VerifierMaskHornRecovery

open Std.Sat
open HistoryWriter.Horn (exceptions)

abbrev Bits (n : ℕ) := Fin n→Bool

def HornAfter (F : CNF (Fin n)) (D : Finset (Fin n)) (orientation : Bits n) : Prop :=
  ∀ c∈F,c.countP (fun l=>decide (l.1∉D) && (l.2 == orientation l.1))≤1

def locked (D : Finset (Fin n)) (i : Fin n) := decide (i∈D)

def hit (mask ports : Bits n) (c : CNF.Clause (Fin n)) :=
  c.any (fun l=>mask l.1 && (ports l.1 == l.2))

def renamed (mask orientation : Bits n) (c : CNF.Clause (Fin n)) : CNF.Clause (Fin n) :=
  (c.filter (fun l=> !(mask l.1))).map (fun l=>(l.1,l.2 == orientation l.1))

def residual (F : CNF (Fin n)) (mask orientation ports : Bits n) : CNF (Fin n) :=
  (F.filter (fun c=> !(hit mask ports c))).map (renamed mask orientation)

def restore (mask orientation ports y : Bits n) (i : Fin n) :=
  if mask i then ports i else y i == orientation i

private theorem equiv_lit (x o b : Bool) : ((x == o) == b)=(x == (b == o)) := by
  cases x <;> cases o <;> cases b <;> rfl

private theorem split_row (mask o p y : Bits n) (c : CNF.Clause (Fin n)) :
    c.eval (restore mask o p y)=(hit mask p c || (renamed mask o c).eval y) := by
  induction c with
  | nil=>rfl
  | cons l c ih=>
    obtain ⟨i,b⟩:=l
    cases hm : mask i <;>
      simp [CNF.Clause.eval_cons,restore,hit,renamed,hm,ih,equiv_lit,Bool.or_assoc,
        Bool.or_left_comm,Bool.or_comm]

/-- A model of the transformed file agrees with the original formula after
restoring its pinned values and the polarity of each unpinned variable. -/
theorem residual_eval (F : CNF (Fin n)) (mask o p y : Bits n) :
    (residual F mask o p).eval y=F.eval (restore mask o p y) := by
  induction F with
  | nil=>rfl
  | cons c F ih=>
    rw [CNF.eval_cons,split_row]
    cases hc : hit mask p c with
    | false=>simpa [residual,hc] using congrArg (fun b=>(renamed mask o c).eval y && b) ih
    | true=>simpa [residual,hc] using ih

private theorem positive_count (mask orientation : Bits n) (c : CNF.Clause (Fin n)) :
    ((renamed mask orientation c).map Prod.snd).count true =
      c.countP (fun l=> !(mask l.1) && (l.2 == orientation l.1)) := by
  induction c with
  | nil=>rfl
  | cons l c ih=>
    obtain ⟨i,b⟩:=l
    cases hm : mask i <;> cases hb : (b == orientation i) <;>
      simpa [renamed,hm,hb,List.countP_cons,List.count_cons] using ih

theorem residual_horn (F : CNF (Fin n)) (D : Finset (Fin n)) (orientation ports : Bits n)
    (good : HornAfter F D orientation) :
    exceptions (residual F (locked D) orientation ports)=0 := by
  apply List.countP_eq_zero.mpr
  intro r hr
  obtain ⟨c,mem,rfl⟩:=List.mem_map.mp hr
  have small:=good c (List.mem_of_mem_filter mem)
  simp only [decide_eq_true_eq,positive_count]
  simpa [locked] using (show ¬1<c.countP (fun l=>decide (l.1∉D) && (l.2 == orientation l.1)) by omega)

theorem residual_records (F : CNF (Fin n)) (mask o p : Bits n) :
    LocalCNF.records (residual F mask o p)≤LocalCNF.records F := by
  induction F with
  | nil=>rfl
  | cons c F ih=>
    have small : (renamed mask o c).length≤c.length := by
      simpa [renamed] using List.length_filter_le (fun l : Fin n×Bool=> !(mask l.1)) c
    cases hc : hit mask p c <;> simp only [residual,List.filter_cons,hc,Bool.not_false,
      Bool.not_true,ite_true,ite_false,Bool.false_eq_true,List.map_cons,LocalCNF.records,
      List.sum_cons] at ih ⊢ <;> omega

end PhysicalPnp.VerifierMaskHornRecovery
