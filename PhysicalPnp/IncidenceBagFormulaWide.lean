import PhysicalPnp.IncidenceBagFormulaRaw
import Mathlib.Data.List.FinRange

/-! A total chart constructor. Open every data variable, process the clauses
one at a time, and close all variables. The full packed source is reproduced
as a list, even before quotienting syntactic order and multiplicity. -/
namespace PhysicalPnp.IncidenceBag.Formula

open Std.Sat

def allVars : (n : ℕ) → Tree n 0
  | 0=>.leaf
  | n+1=>.newVar (allVars n)

def insertLits (cs : CNF.Clause (Fin n)) (t : Tree n 1) : Tree n 1 :=
  cs.foldr (fun l r=>.literal l.1 0 l.2 r) t

def rows (n : ℕ) : CNF (Fin n)→Tree n 0
  | []=>allVars n
  | c::f=>.forgetClause (insertLits c (.newClause (rows n f)))

private def inherited (cs : CNF.Clause (Fin n)) (t : Tree n 1) :
    Hidden (insertLits cs t) ≃ Hidden t :=
  match cs with | []=>Equiv.refl _ | _::ss=>inherited ss t

private theorem row_parts (cs : CNF.Clause (Fin n)) (t : Tree n 1) (names : Fin n→α)
    (fresh : Hidden (insertLits cs t)→α) :
    let src:=fragment t names (fresh∘(inherited cs t).symm)
    let dst:=fragment (insertLits cs t) names fresh
    dst.closed=src.closed ∧ dst.active 0=cs.relabel names++src.active 0 := by
  induction cs with
  | nil=>exact ⟨rfl,rfl⟩
  | cons hd cs ih=>
    obtain ⟨h,k⟩:=ih fresh
    refine ⟨h,?_⟩
    change Function.update (fragment (insertLits cs t) names fresh).active (0 : Fin 1) ((names hd.1,hd.2)::(fragment (insertLits cs t) names fresh).active 0) (0 : Fin 1)=_
    rw [Function.update_self,k]
    rfl

private theorem all_empty : ∀n,Hidden (allVars n)→False
  | 0,h=>Fin.elim0 h
  | n+1,h=>all_empty n h

private theorem no_private (f : CNF (Fin n)) : Hidden (rows n f)→False := by
  induction f with
  | nil=>exact all_empty n
  | cons c f ih=>exact fun h=>ih (inherited c (.newClause (rows n f)) h)

private theorem all_closed (n : ℕ) (names : Fin n→α) (fresh : Hidden (allVars n)→α) :
    (fragment (allVars n) names fresh).closed=[] := by
  induction n with | zero=>rfl | succ n ih=>exact ih _ _

theorem rows_exact (f : CNF (Fin n)) (names : Fin n→α) (fresh : Hidden (rows n f)→α) :
    (fragment (rows n f) names fresh).closed=f.relabel names := by
  induction f with
  | nil=>exact all_closed .. 
  | cons c f ih=>
    let t:=Tree.newClause (rows n f)
    obtain ⟨base,clause⟩:=row_parts c t names fresh
    change (fragment (insertLits c t) names fresh).active 0::(fragment (insertLits c t) names fresh).closed=_
    rw [base,clause]
    change (c.relabel names++[])::(fragment (rows n f) names _).closed=_
    rw [List.append_nil,ih]
    rfl

def closeVars : (n : ℕ) → Tree n c→Tree 0 c
  | 0,t=>t
  | n+1,t=>closeVars n (.forgetVar t)

/-- Name each independent forget slot with its original packed public key. -/
def closingNames : (n : ℕ) → (t : Tree n c)→ (Fin n→α)→(Hidden t→α)→Hidden (closeVars n t)→α
  | 0,_,_,fresh=>fresh
  | n+1,t,names,fresh=>closingNames n (.forgetVar t) (Fin.tail names)
      (fun | none=>names 0 | some i=>fresh i)

theorem close_exact (n : ℕ) (t : Tree n c) (names : Fin n→α) (fresh : Hidden t→α) :
    fragment (closeVars n t) Fin.elim0 (closingNames n t names fresh)=fragment t names fresh := by
  induction n with
  | zero=>
    have e : names=Fin.elim0 := Subsingleton.elim .. 
    subst names; rfl
  | succ n ih=>
    change fragment (closeVars n (.forgetVar t)) Fin.elim0 (closingNames n (.forgetVar t) _ _)=_
    rw [ih]
    change fragment t (Fin.cons (names 0) (Fin.tail names)) fresh=_
    congr 1
    funext i; cases i using Fin.cases <;> rfl

private def regroup (n : ℕ) (T : Type) : Fin n ⊕ Option T → Fin (n+1) ⊕ T
  | .inl i=>.inl i.succ
  | .inr none=>.inl 0
  | .inr (some x)=>.inr x

private theorem regroup_injective (n : ℕ) (T : Type) : Function.Injective (regroup n T) := by
  rintro (i|_|x) (j|_|y) h <;> simp_all [regroup]
  exact (Fin.succ_ne_zero _) h.symm

theorem closing_unique (n : ℕ) (t : Tree n c) (names : Fin n→α) (fresh : Hidden t→α)
    (different : Function.Injective (Sum.elim names fresh)) :
    Function.Injective (closingNames n t names fresh) := by
  induction n with
  | zero=>exact different.comp Sum.inr_injective
  | succ n ih=>
    apply ih
    have split : Sum.elim (Fin.tail names) (fun h : Option (Hidden t) =>
        match h with | none=>names 0 | some i=>fresh i)=(Sum.elim names fresh) ∘ regroup n (Hidden t) := by
      funext z; rcases z with z|_|z <;> rfl
    exact (split.symm ▸ (different.comp (regroup_injective n (Hidden t))))

def wideTree (f : CNF (Fin n)) := closeVars n (rows n f)

def wideName (f : CNF (Fin n)) (names : Fin n→ℕ) : Hidden (wideTree f)→ℕ :=
  closingNames n (rows n f) names (fun h=>(no_private f h).elim)

def wide (f : CNF (Fin n)) (names : Fin n→ℕ) : Chart :=
  ⟨wideTree f,Vector.ofFn (wideName f names ∘ (index (wideTree f)).symm)⟩

private theorem wide_get (f : CNF (Fin n)) (names : Fin n→ℕ) :
    (wide f names).names.get=wideName f names ∘ (index (wideTree f)).symm := by
  funext i; simp [wide,Vector.get]

theorem wide_reproduces (f : CNF (Fin n)) (names : Fin n→ℕ) :
    chartFormula (wide f names)=f.relabel names := by
  unfold chartFormula
  rw [wide_get]
  change (fragment (wideTree f) Fin.elim0 ((wideName f names ∘ (index (wideTree f)).symm)∘index (wideTree f))).closed=_
  simp only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  exact (congrArg Fragment.closed (close_exact n (rows n f) names (fun h=>(no_private f h).elim))).trans
    (rows_exact f names _)

theorem wide_nodup (f : CNF (Fin n)) (names : Fin n→ℕ) (unique : Function.Injective names) :
    (wide f names).names.toList.Nodup := by
  have h : Function.Injective (wideName f names) := by
    apply closing_unique
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (unique eq)
    · exact (no_private f j).elim
    · exact (no_private f i).elim
    · exact (no_private f i).elim
  have fresh := h.comp (index (wideTree f)).symm.injective
  simpa [wide] using List.nodup_ofFn_ofInjective fresh

theorem wide_valid (f : CNF (Fin n)) (names : Fin n→ℕ) (unique : Function.Injective names) :
    accepts (wide f names) (f.relabel names)=true :=
  (accepts_iff ..).mpr ⟨wide_nodup f names unique, by rw [wide_reproduces]⟩

def fromPacked (p : SpectralRawFormula.Packed) : Chart := wide p.formula p.names.get

def fromWord (x : Word) : Option Chart := (SpectralRawFormula.parse x).map fromPacked

theorem packed_valid (F : CNF ℕ) : accepts (fromPacked (SpectralRawFormula.pack F)) F=true := by
  let p:=SpectralRawFormula.pack F
  have nd : p.names.Nodup := List.nodup_dedup _
  have good:=wide_valid p.formula p.names.get (List.nodup_iff_injective_get.mp nd)
  have rest : p.formula.relabel p.names.get=F := SpectralRawFormula.restore F
  rw [rest] at good
  exact good

theorem constructed (x : Word) (chart : Chart) (built : fromWord x=some chart) :
    check x chart=some (HistoryCNF.binarySATLanguage x) := by
  cases parsed:HistoryCNF.parse x with
  | none=>simp [fromWord,SpectralRawFormula.parse,parsed] at built
  | some f=>
    simp [fromWord,SpectralRawFormula.parse,parsed] at built
    subst chart
    have ran : check x (fromPacked (SpectralRawFormula.pack f))=
        some (verdict (fromPacked (SpectralRawFormula.pack f)).tree) := by
      simp [check,parsed,packed_valid]
    exact ran.trans (congrArg some (checked x _ _ ran))

theorem constructible (x : Word) :
    (fromWord x).isSome=(HistoryCNF.parse x).isSome := by
  cases p:HistoryCNF.parse x <;> simp [fromWord,SpectralRawFormula.parse,p]

end PhysicalPnp.IncidenceBag.Formula
