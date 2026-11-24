import PhysicalPnp.ClauseFrontierForestCounts
import PhysicalPnp.Transmission

/-! Three address bits select a bank. Its rows require each data bit to have
both values. Their failure sets overlap without admitting any first leaf of
the exact intersection test. -/
namespace PhysicalPnp.ClauseFrontierForestCycle

open Std.Sat
open LocalReferenceSpin (Formula)
open ClauseLocalAffine (Bits)

abbrev Bank := Fin 3 → Bool
abbrev sites (n : ℕ) := 3+(n+2)
abbrev Label (n : ℕ) := Bank × (Fin (n+2) × Bool)

def numbering (n : ℕ) : Fin 3 ⊕ Fin (n+2) ≃ Fin (sites n) := finSumFinEquiv
def addr (n : ℕ) (i : Fin 3) := numbering n (.inl i)
def data (i : Fin (n+2)) := numbering n (.inr i)
def store (bank : Bank) (bits : Fin (n+2) → Bool) : Bits (sites n) :=
  Sum.elim bank bits ∘ (numbering n).symm

@[simp] theorem store_addr (w : Bank) (bits : Fin (n+2) → Bool) (i : Fin 3) :
    store w bits (addr n i)=w i := by simp [store,addr]
@[simp] theorem store_data (w : Bank) (bits : Fin (n+2) → Bool) (i : Fin (n+2)) :
    store w bits (data i)=bits i := by simp [store,data]

def row (l : Label n) : CNF.Clause (Fin (sites n)) :=
  ((List.finRange 3).map (fun i=>(addr n i,!l.1 i))) ++ [(data l.2.1,!l.2.2)]

def labels (n : ℕ) : List (Label n) :=
  (Transmission.assignments 3).product ((List.finRange (n+2)).product [false,true])

def formula (n : ℕ) : Formula (sites n) := (labels n).map row

theorem mem_labels (l : Label n) : l∈labels n := by
  obtain ⟨w,i,b⟩:=l
  cases b <;> simp [labels,Transmission.mem_assignments]

theorem row_mem (l : Label n) : row l∈formula n := List.mem_map.mpr ⟨l,mem_labels l,rfl⟩

theorem row_false (l : Label n) (x : Bits (sites n)) :
    (row l).eval x=false ↔ (∀i,x (addr n i)=l.1 i) ∧ x (data l.2.1)=l.2.2 := by
  simp only [row,CNF.Clause.eval,List.any_append,Bool.or_eq_false_iff,List.any_map,
    List.any_eq_false,Function.comp_apply,List.mem_finRange,true_implies,List.mem_singleton,
    forall_eq,beq_iff_eq]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun i=>by specialize a i; cases h : x (addr n i) <;> cases k : l.1 i <;> simp_all,
      by cases h : x (data l.2.1) <;> cases k : l.2.2 <;> simp_all⟩
  · rintro ⟨a,b⟩
    exact ⟨fun i=>by rw [a i]; cases l.1 i <;> decide,by rw [b]; cases l.2.2 <;> decide⟩

theorem unsat (n : ℕ) (x : Bits (sites n)) : (formula n).eval x=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let i : Fin (n+2) := 0
  let l : Label n := (fun j=>x (addr n j),i,x (data i))
  have := List.all_eq_true.mp yes (row l) (row_mem l)
  rw [(row_false l x).mpr ⟨fun _=>rfl,rfl⟩] at this
  contradiction

/-- A failure cylinder cannot contain a different cylinder of the same family. -/
theorem failure_subset {a p : Label n}
    (h : ∀x : Bits (sites n),(row a).eval x=false → (row p).eval x=false) : a=p := by
  obtain ⟨w,i,b⟩:=a
  obtain ⟨v,j,c⟩:=p
  have test (bits : Fin (n+2) → Bool) (hi : bits i=b) :
      (∀k,w k=v k) ∧ bits j=c := by
    have accepted := h (store w bits) ((row_false _ _).mpr ⟨by simp,by simpa using hi⟩)
    simpa only [store_addr,store_data] using (row_false _ _).mp accepted
  obtain ⟨bank,bit⟩:=test (fun _=>b) rfl
  have sitesEq : i=j := by
    by_contra ne
    have t:= (test (Function.update (fun _=>b) j (!b)) (by simp [Function.update_of_ne ne])).2
    simp only [Function.update_self] at t
    cases b <;> cases c <;> simp_all
  exact Prod.ext (funext bank) (Prod.ext sitesEq bit)

theorem row_injective (n : ℕ) : Function.Injective (@row n) :=
  fun _ _ eq=>failure_subset (fun _ hit=>eq ▸ hit)

theorem nodup (n : ℕ) : (formula n).Nodup := by
  have banks : (Transmission.assignments 3).Nodup :=
    (List.nodup_finRange _).map (Transmission.wordIndex 3).symm.injective
  exact (banks.product ((List.nodup_finRange (n+2)).product (by decide : [false,true].Nodup))).map
    (row_injective n)

theorem rows (n : ℕ) : (formula n).length = 16*(n+2) := by
  have prodLength {α β : Type} (u : List α) (v : List β) : (u.product v).length=u.length*v.length :=
    List.length_product u v
  simp [formula,labels,prodLength,Transmission.assignments]
  omega

private def other (i : Fin (n+2)) : Fin (n+2) := if i=0 then 1 else 0

private theorem other_ne (i : Fin (n+2)) : other i ≠ i := by
  by_cases h : i=0
  · subst i; simp [other,Fin.ext_iff]
  · simp [other,h,Ne.symm h]

/-- Every point of a child failure set also fails a distinct row. Which
second row it fails can depend on the point. -/
theorem another (l : Label n) (x : Bits (sites n)) (hit : (row l).eval x=false) :
    ∃k : Label n,k≠l ∧ (row k).eval x=false := by
  let i:=other l.2.1
  refine ⟨(l.1,i,x (data i)),fun eq=>other_ne l.2.1 (congrArg (fun q : Label n=>q.2.1) eq),?_⟩
  exact (row_false _ _).mpr ⟨((row_false ..).mp hit).1,rfl⟩

/-- Each putative child and different parent have a concrete assignment
failing the child and another row but satisfying the proposed parent. -/
def Obstructs (F : Formula n) := ∀ c∈F,∀p∈F,c≠p →
  ∃x : Bits n,∃d∈F,d≠c ∧ c.eval x=false ∧ d.eval x=false ∧ p.eval x=true

theorem obstruction (n : ℕ) : Obstructs (formula n) := by
  intro c hc p hp ne
  obtain ⟨a,_,rfl⟩:=List.mem_map.mp hc
  obtain ⟨t,_,rfl⟩:=List.mem_map.mp hp
  have witness : ¬∀x : Bits (sites n),(row a).eval x=false → (row t).eval x=false :=
    fun h=>ne (congrArg row (failure_subset h))
  push_neg at witness
  obtain ⟨x,hx,good⟩:=witness
  obtain ⟨k,diff,second⟩:=another a x hx
  exact ⟨x,row k,row_mem k,fun eq=>diff (row_injective _ eq),hx,second,by simpa using good⟩

open ClauseFrontierForest
open ClauseFrontierFlatCount (failureCount space)

/-- The exact counting oracle rejects every possible first parent. -/
theorem no_ear {F : Formula n} (ob : Obstructs F) (clean : F.Nodup)
    (order : (c::rest).Perm F) (member : p∈rest) : ¬Ear (failureCount []) c p rest := by
  intro ear_
  have nd := List.nodup_cons.mp (order.nodup_iff.mpr clean)
  obtain ⟨x,d,hd,ne,hc,over,good⟩:=ob c (order.mem_iff.mp List.mem_cons_self) p
    (order.mem_iff.mp (List.mem_cons_of_mem _ member)) (fun eq=>nd.1 (eq ▸ member))
  have hrest : d∈rest := (List.mem_cons.mp (order.mem_iff.mpr hd)).resolve_left ne
  have ambient : x∈space [] := (ClauseFrontierFlatCount.mem_space ..).mpr (by simp [ClauseLocalAffine.Satisfies])
  have hp := (ear_contains _ fails _ (query_exact []) _ _ _).mp ear_ d hrest x ambient
    ((mem_fails ..).mpr hc) ((mem_fails ..).mpr over)
  rw [(mem_fails ..).mp hp] at good
  contradiction

theorem no_order {F G : Formula n} (ob : Obstructs F) (clean : F.Nodup)
    (size : 1<F.length) (order : G.Perm F) : ¬ ValidOrder (failureCount []) G := by
  have same:=order.length_eq
  cases G with
  | nil=>simp_all
  | cons c cs=>
    intro valid
    rcases valid.1 with empty|⟨p,mem,ear_⟩
    · subst cs; simp only [List.length_cons,List.length_nil] at same; omega
    · exact no_ear ob clean order mem ear_

theorem every_order (n : ℕ) (G : Formula (sites n)) (order : G.Perm (formula n)) :
    (prepare (failureCount []) G).certified=false := by
  apply Bool.eq_false_iff.mpr
  exact fun h=>no_order (obstruction n) (nodup n) (by rw [rows]; omega) order
    ((prepare_certified ..).mp h)

end PhysicalPnp.ClauseFrontierForestCycle
