import PhysicalPnp.ClauseWalshCliqueSize
import PhysicalPnp.ParityCliqueCut

/-! Transfer the all-order information bound to the actual public Walsh
records of a formula whose satisfying assignment is already known. -/

namespace PhysicalPnp.ClauseWalshClique

open IsingPatchNetwork (Increasing)
open ParityCliqueCut (Consistent observe)
open ParityBasis (Word)
open ClauseWalsh (parity)

def readRows (es : List (Increasing (n+1))) (x : Fin n→Bool) (i : Fin es.length) :=
  parity (support es[i]) x

def RawConsistent (pre post : List (Increasing (n+1))) (a : Fin pre.length→Bool) (b : Fin post.length→Bool) :=
  ∃ x : Fin n→Bool,readRows pre x=a ∧ readRows post x=b

theorem consistency (pre post : List (Increasing (n+1))) (a : Fin pre.length→Bool) (b : Fin post.length→Bool) :
    RawConsistent pre post a b ↔ Consistent pre post a b := by
  have forward (es : List (Increasing (n+1))) (x : Fin n→Bool) :
      readRows es x=observe es (Fin.cons false x) := funext (fun i=>measured es[i] x)
  have back (es : List (Increasing (n+1))) (x : Fin (n+1)→Bool) :
      readRows es (fun i=>x i.succ ^^ x 0)=observe es x := funext (fun i=>gauge es[i] x)
  constructor
  · rintro ⟨x,h,g⟩
    exact ⟨Fin.cons false x,(forward _ _).symm.trans h,(forward _ _).symm.trans g⟩
  · rintro ⟨x,h,g⟩
    exact ⟨_,(back _ _).trans h,(back _ _).trans g⟩

private theorem lift_order (hn : 2≤n) (ss : List (Finset (Fin n))) (member : ∀s∈ss,s∈rows n) :
    ∃ es : List (Increasing (n+1)),es.map support=ss := by
  induction ss with
  | nil => exact ⟨[],rfl⟩
  | cons s ss ih =>
    obtain ⟨e,eq⟩ := (named hn s).1 (member s List.mem_cons_self)
    obtain ⟨es,tail⟩ := ih (fun t h=>member t (List.mem_cons_of_mem _ h))
    exact ⟨e::es,by simp [eq,tail]⟩

theorem every_public_order (hn : 2≤n) (order : List (Finset (Fin n))) (same : order.Perm (rows n)) :
    ∃ (es : List (Increasing (n+1))) (q : ℕ),es.map support=order ∧ q<es.length ∧
      ∀ {M : Type} [Fintype M] (send : (Fin (es.take q).length→Bool)→M)
        (read : M→(Fin (es.drop q).length→Bool)→Bool),
        (∀ a b,read (send a) b=true ↔ RawConsistent (es.take q) (es.drop q) a b) →
          2^(n-1)≤Fintype.card M := by
  obtain ⟨es,eq⟩ := lift_order hn order (fun _ h=>same.mem_iff.mp h)
  have all (e : Increasing (n+1)) : e∈es := by
    have h := same.mem_iff.mpr ((named hn _).2 ⟨e,rfl⟩)
    rw [←eq] at h
    obtain ⟨p,hp,id⟩ := List.mem_map.mp h
    exact support_injective id ▸ hp
  obtain ⟨q,bound,lower⟩ := ParityCliqueCut.all_orders es (by omega) all
  refine ⟨es,q,eq,bound,?_⟩
  intro M _ send read correct
  have h := lower send read (fun a b=>(correct a b).trans (consistency _ _ _ _))
  simpa only [show n+1-2=n-1 by omega] using h

theorem hundred :
    (formula 100).length=4950 ∧ ClauseParityBudget.budget (formula 100)=4950 ∧
      (ParityBasis.compile (rows 100)).checks=4950 ∧
      (formula 100).eval (fun _=>true)=true := by
  have count := edge_count 100
  have len := clauses 100
  have total : (formula 100).length=4950 := by omega
  exact ⟨total,(budget_eq (by decide : 2≤100)).trans total,(checks_eq (by decide : 2≤100)).trans total,satisfies _⟩

end PhysicalPnp.ClauseWalshClique
