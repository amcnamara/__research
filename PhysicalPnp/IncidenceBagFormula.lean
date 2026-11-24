import PhysicalPnp.IncidenceBag
import Std.Sat.CNF.Relabel
import Mathlib.Logic.Equiv.Fin.Basic

/-! Compile a nice incidence chart into literal lists. A forgotten variable
introduces an independent name, including in separate children of a join.
Shared live variable and clause slots refer to the same names and clauses. -/
namespace PhysicalPnp.IncidenceBag.Formula

open Std.Sat

def Hidden : Tree v c → Type
  | .leaf=>Fin 0
  | .newVar t | .newClause t | .literal _ _ _ t | .forgetClause t | .permute _ _ t=>Hidden t
  | .forgetVar t=>Option (Hidden t)
  | .join l r=>Hidden l ⊕ Hidden r

def count : Tree v c → ℕ
  | .leaf=>0
  | .newVar t | .newClause t | .literal _ _ _ t | .forgetClause t | .permute _ _ t=>count t
  | .forgetVar t=>count t+1
  | .join l r=>count l+count r

/-- At a forget node the new variable is last; at a join all left names
precede all right names. This numbering depends only on the chart. -/
def index : (t : Tree v c)→Hidden t ≃ Fin (count t)
  | .leaf=>Equiv.refl _
  | .newVar t | .newClause t | .literal _ _ _ t | .forgetClause t | .permute _ _ t=>index t
  | .forgetVar t=>(index t).optionCongr.trans finSuccEquivLast.symm
  | .join l r=>((index l).sumCongr (index r)).trans finSumFinEquiv

def witnessOf : (t : Tree v c)→(Hidden t→Bool)→t.Witness
  | .leaf,_=>()
  | .newVar t,a | .newClause t,a | .literal _ _ _ t,a | .forgetClause t,a | .permute _ _ t,a=>witnessOf t a
  | .forgetVar t,a=>(a none,witnessOf t (a∘some))
  | .join l r,a=>(witnessOf l (a∘Sum.inl),witnessOf r (a∘Sum.inr))

def privateBits : (t : Tree v c)→t.Witness→Hidden t→Bool
  | .leaf,_=>Fin.elim0
  | .newVar t,w | .newClause t,w | .literal _ _ _ t,w | .forgetClause t,w | .permute _ _ t,w=>privateBits t w
  | .forgetVar t,w=>fun | none=>w.1 | some i=>privateBits t w.2 i
  | .join l r,w=>Sum.elim (privateBits l w.1) (privateBits r w.2)

theorem witness_bits (t : Tree v c) (w : t.Witness) : witnessOf t (privateBits t w)=w := by
  induction t with
  | leaf=>cases w; rfl
  | newVar t ih | newClause t ih | literal _ _ _ t ih | forgetClause t ih | permute _ _ t ih=>exact ih _
  | forgetVar t ih=>exact Prod.ext rfl (ih _)
  | join l r il ir=>exact Prod.ext (il _) (ir _)

theorem bits_witness (t : Tree v c) (a : Hidden t→Bool) : privateBits t (witnessOf t a)=a := by
  induction t with
  | leaf=>funext i; exact Fin.elim0 i
  | newVar t ih | newClause t ih | literal _ _ _ t ih | forgetClause t ih | permute _ _ t ih=>exact ih _
  | forgetVar t ih=>
    funext i
    cases i with
    | none=>rfl
    | some j=>exact congrFun (ih (a∘some)) j
  | join l r il ir=>
    funext i
    cases i with
    | inl j=>exact congrFun (il (a∘Sum.inl)) j
    | inr j=>exact congrFun (ir (a∘Sum.inr)) j

def witnessEquiv (t : Tree v c) : t.Witness ≃ Bits (count t) where
  toFun w:=privateBits t w ∘ (index t).symm
  invFun a:=witnessOf t (a∘index t)
  left_inv w:=by simp [Function.comp_assoc,witness_bits]
  right_inv a:=by simp [bits_witness,Function.comp_assoc]

structure Fragment (α : Type) (c : ℕ) where
  closed : CNF α
  active : Fin c → CNF.Clause α

def fragment (t : Tree v c) (names : Fin v → α) (fresh : Hidden t → α) : Fragment α c :=
  match t with
  | .leaf=>⟨[],Fin.elim0⟩
  | .newVar s=>fragment s (Fin.tail names) fresh
  | .newClause s=>let f:=fragment s names fresh; ⟨f.closed,Fin.cons [] f.active⟩
  | .literal i j sign s=>
    let f:=fragment s names fresh
    ⟨f.closed,Function.update f.active j ((names i,sign)::f.active j)⟩
  | .forgetVar s=>fragment s (Fin.cons (fresh none) names) (fresh∘some)
  | .forgetClause s=>let f:=fragment s names fresh; ⟨f.active 0::f.closed,Fin.tail f.active⟩
  | .join l r=>
    let p:=fragment l names (fresh∘Sum.inl)
    let q:=fragment r names (fresh∘Sum.inr)
    ⟨p.closed++q.closed,fun j=>p.active j++q.active j⟩
  | .permute σ τ s=>let f:=fragment s (names∘σ.symm) fresh; ⟨f.closed,f.active∘τ⟩

def Fragment.read (s : Fragment α c) (a : α→Bool) : Bool × Bits c :=
  (s.closed.eval a,fun j=>(s.active j).eval a)

private theorem cons_natural (a : α→β) (x : α) (f : Fin n→α) :
    a ∘ Fin.cons x f=Fin.cons (a x) (a ∘ f) := by
  funext i; cases i using Fin.cases <;> rfl

theorem fragment_eval (t : Tree v c) (names : Fin v→α) (fresh : Hidden t→α) (a : α→Bool) :
    (fragment t names fresh).read a=t.evaluate (a∘names) (witnessOf t (a∘fresh)) := by
  induction t with
  | leaf=>exact Prod.ext rfl (Subsingleton.elim _ _)
  | newVar t ih=>exact ih _ _
  | newClause t ih=>
    have h:=ih names fresh
    simp only [Tree.evaluate,witnessOf,←h]
    apply Prod.ext
    · rfl
    · funext i; cases i using Fin.cases <;> rfl
  | literal i j s t ih=>
    have h:=ih names fresh
    change _ = ((t.evaluate (a∘names) (witnessOf t (a∘fresh))).1,
      mark (t.evaluate (a∘names) (witnessOf t (a∘fresh))).2 j (a (names i)==s))
    rw [←h]
    apply Prod.ext
    · rfl
    · funext p
      by_cases atSite:p=j
      · subst p; simp [fragment,Fragment.read,mark,Bool.or_comm]
      · simp [fragment,Fragment.read,mark,Function.update_of_ne atSite]
  | forgetVar t ih=>
    simpa only [fragment,Tree.evaluate,witnessOf,consBit,cons_natural,Function.comp_assoc,
      Function.comp_apply] using ih (Fin.cons (fresh none) names) (fresh∘some)
  | forgetClause t ih=>
    simp only [Tree.evaluate,witnessOf,←ih names fresh]
    apply Prod.ext
    · simp [fragment,Fragment.read,Bool.and_comm]
    · rfl
  | join l r il ir=>
    simp only [Tree.evaluate,witnessOf,Function.comp_assoc,←il names (fresh∘Sum.inl),
      ←ir names (fresh∘Sum.inr),fragment,Fragment.read,CNF.eval_append]
    apply Prod.ext
    · rfl
    · funext j; simp [CNF.Clause.eval,mergeBits,List.any_append]
  | permute σ τ t ih=>
    simp only [Tree.evaluate,witnessOf,Function.comp_assoc,←ih (names∘σ.symm) fresh,fragment,Fragment.read]
    rfl

def compile (t : Tree 0 0) : CNF (Fin (count t)) := (fragment t Fin.elim0 (index t)).closed

theorem compile_eval (t : Tree 0 0) (a : Bits (count t)) :
    (compile t).eval a=(t.evaluate nilBits ((witnessEquiv t).symm a)).1 := by
  have same : a∘(Fin.elim0 : Fin 0→Fin (count t))=nilBits := Subsingleton.elim .. 
  simpa only [compile,Fragment.read,same,witnessEquiv] using
    congrArg Prod.fst (fragment_eval t Fin.elim0 (index t) a)

theorem verdict_sat (t : Tree 0 0) : verdict t=true ↔ ∃a,(compile t).eval a=true := by
  rw [verdict_iff]
  constructor
  · rintro ⟨w,ok⟩; exact ⟨witnessEquiv t w,by simpa [compile_eval] using ok⟩
  · rintro ⟨a,ok⟩; exact ⟨_,(compile_eval t a) ▸ ok⟩

end PhysicalPnp.IncidenceBag.Formula
