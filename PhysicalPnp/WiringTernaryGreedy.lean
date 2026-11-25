import PhysicalPnp.WiringTernaryEliminate
import Mathlib.Tactic.LinearCombination

/-! Avoidance by peeling. A parameter that occurs in at most two distinct
normalized affine forms may be assigned last. Once the other parameters
have been set, each such form rules out one of three field symbols. -/
namespace PhysicalPnp.WiringTernary

open SharingCircle (Triple)
open WiringResidue (Wiring formula)

def monic (j : Fin d) (A : Form d) : Form d := A.scale (reciprocal (A.coef.get j))
def active (j : Fin d) (as : List (Form d)) :=
  ((as.filter (fun A=>A.coef.get j !=0)).map (monic j)).dedup
def inactive (j : Fin d) (as : List (Form d)) := as.filter (fun A=>A.coef.get j==0)

theorem monic_at (j : Fin d) (A : Form d) (live : A.coef.get j≠0) : (monic j A).coef.get j=1 := by
  simpa [monic,Form.scale,Vector.get] using inv_mul_cancel₀ live

theorem monic_scale (j : Fin d) (A : Form d) {s : Scalar} (nz : s≠0) :
    monic j (A.scale s)=monic j A := by
  obtain ⟨b,C⟩:=A
  simp [monic,Form.scale,Vector.get,mul_inv_rev,←mul_assoc,nz]

def root (j : Fin d) (x : Vector Scalar d) (A : Form d) := x.get j-A.eval x.get
def put (x : Vector Scalar d) (j : Fin d) (v : Scalar) : Vector Scalar d := x.set j v

theorem put_eq (x : Vector Scalar d) (j : Fin d) (v : Scalar) :
    (put x j v).get=Function.update x.get j v := by
  funext i
  change (x.set j.val v)[i.val]=_
  by_cases h:i=j
  · subst i;rw [Vector.getElem_set_self,Function.update_self]
  · have neq : j.val ≠ i.val :=fun p=>h (Fin.ext p.symm)
    rw [Vector.getElem_set_ne _ _ neq,Function.update_of_ne h];rfl

theorem root_iff (j : Fin d) (x : Vector Scalar d) (A : Form d) (live : A.coef.get j≠0) (v : Scalar) :
    A.eval (put x j v).get=0 ↔ v=root j x (monic j A) := by
  have nz : (A.coef.get j)⁻¹≠0:=inv_ne_zero live
  rw [←mul_eq_zero_iff_left nz,←Form.scale_eval,←show monic j A=A.scale (A.coef.get j)⁻¹ from by simp [monic],
    put_eq,Form.update_eval,monic_at _ _ live,one_mul,root]
  constructor <;> intro h <;> linear_combination h

def blank (d : ℕ) : Vector Scalar d := Vector.replicate d 0
def Clear (as : List (Form d)) (v : Vector Scalar d) := ∀A∈as,A.eval v.get≠0

def permitted (as : List (Form d)) (v : Vector Scalar d) : Bool := as.all (fun A=>A.eval v.get !=0)
@[simp] theorem permitted_iff (as : List (Form d)) (v : Vector Scalar d) : permitted as v=true ↔ Clear as v := by
  simp [permitted,Clear]

def symbols : List Scalar := [0,1,2]
theorem all_symbols_mem : ∀x : Scalar,x∈symbols:=by decide

def choose (j : Fin d) (as : List (Form d)) (x : Vector Scalar d) : Option Scalar :=
  let bad:=(active j as).map (root j x)
  symbols.find? (fun t=> !bad.contains t)

theorem choose_exists (j : Fin d) (as : List (Form d)) (x : Vector Scalar d)
    (few : (active j as).length≤2) : ∃t, choose j as x=some t := by
  let bad:=(active j as).map (root j x)
  cases h : choose j as x with
  | some t=>exact ⟨t,rfl⟩
  | none=>
    have all_ (a : Scalar) : a∈bad := by
      have no:=List.find?_eq_none.mp h a (all_symbols_mem a)
      simpa [bad] using no
    have covers : Finset.univ⊆bad.toFinset:=fun a _=>List.mem_toFinset.mpr (all_ a)
    have length : bad.length≤2:=by simpa [bad] using few
    have many := (Finset.card_le_card covers).trans bad.toFinset_card_le
    have three : (Finset.univ : Finset Scalar).card=3:=by decide
    omega

theorem choose_clear (j : Fin d) (as : List (Form d)) (x : Vector Scalar d) (v : Scalar)
    (h : choose j as x=some v) (past : Clear (inactive j as) x) : Clear as (put x j v) := by
  have unbanned : v∉(active j as).map (root j x) := by
    simpa using List.find?_some
      (p:=fun t=> !((active j as).map (root j x)).contains t) h
  intro A mem
  by_cases off:A.coef.get j=0
  · have old:=past A (List.mem_filter.mpr ⟨mem,by simp [off]⟩)
    simpa [put_eq,Form.update_eval,off] using old
  · intro bad
    apply unbanned
    apply List.mem_map.mpr
    refine ⟨monic j A,?_,((root_iff j x A off v).mp bad).symm⟩
    apply List.mem_dedup.mpr
    exact List.mem_map.mpr ⟨A,List.mem_filter.mpr ⟨mem,by simp [off]⟩,rfl⟩

def execute : List (Fin d)→List (Form d)→Option (Vector Scalar d)
  | [],as=>if permitted as (blank d) then some (blank d) else none
  | j::js,as=>do
    let x←execute js (inactive j as)
    let v←choose j as x
    return put x j v

theorem execute_sound (order : List (Fin d)) (as : List (Form d)) (x : Vector Scalar d)
    (hit : execute order as=some x) : Clear as x := by
  induction order generalizing as x with
  | nil=>
    simp only [execute] at hit
    split at hit
    · obtain rfl:=Option.some.inj hit;exact permitted_iff .. |>.mp (by assumption)
    · contradiction
  | cons j js ih=>
    cases a:execute js (inactive j as) with
    | none=>simp [execute,a] at hit
    | some u=>
      cases c:choose j as u with
      | none=>simp [execute,a,c] at hit
      | some v=>
        have eq : put u j v=x:=by simpa [execute,a,c] using hit
        exact eq ▸ choose_clear j as u v c (ih _ _ a)

def Covered : List (Fin d)→List (Form d)→Prop
  | [],as=>Clear as (blank d)
  | j::js,as=>(active j as).length≤2 ∧ Covered js (inactive j as)

theorem execute_complete (order : List (Fin d)) (as : List (Form d)) (ok : Covered order as) :
    ∃x,execute order as=some x := by
  induction order generalizing as with
  | nil=>exact ⟨blank d,by simp [execute,(permitted_iff ..).mpr ok]⟩
  | cons j js ih=>
    obtain ⟨x,hx⟩:=ih _ ok.2
    obtain ⟨v,hv⟩:=choose_exists j as x ok.1
    exact ⟨put x j v,by simp [execute,hx,hv]⟩

/-- The first currently sparse parameter is placed last. The base case
checks all remaining constraints on the zero parameter vector. -/
def discover : ℕ→List (Fin d)→List (Form d)→Option (List (Fin d))
  | 0,_,as=>if permitted as (blank d) then some [] else none
  | fuel+1,cols,as=>
    match cols.find? (fun j=>decide ((active j as).length≤2)) with
    | none=>none
    | some j=>(discover fuel (cols.erase j) (inactive j as)).map (j::·)

theorem discovered (fuel : ℕ) (cols : List (Fin d)) (as : List (Form d)) (o : List (Fin d))
    (h : discover fuel cols as=some o) : Covered o as := by
  induction fuel generalizing cols as o with
  | zero=>
    simp only [discover] at h
    split at h
    · obtain rfl:=Option.some.inj h;exact (permitted_iff ..).mp (by assumption)
    · contradiction
  | succ n ih=>
    cases j:cols.find? (fun i=>decide ((active i as).length≤2)) with
    | none=>simp [discover,j] at h
    | some idx=>
      obtain ⟨rest,hr,rfl⟩:=Option.map_eq_some_iff.mp (show _ from (by simpa only [discover,j] using h))
      exact ⟨of_decide_eq_true (List.find?_some (p:=fun i=>decide ((active i as).length≤2)) j),ih _ _ _ hr⟩

def entries (C : Chart n d) : List (Form d) := C.toArray.toList
def greedy (C : Chart n d) : Option (Vector Scalar d) := do
  let as:=entries C
  let order←discover d (List.finRange d) as
  execute order as

theorem entry_mem (C : Chart n d) (i : Fin n) : C.get i∈entries C := by
  change C.toArray[i.val]∈C.toArray.toList
  simp

theorem greedy_sound (C : Chart n d) (x : Vector Scalar d) (got : greedy C=some x) :
    NowhereZero (realize C x.get) := by
  cases h:discover d (List.finRange d) (entries C) with
  | none=>simp [greedy,h] at got
  | some order=>
    have good:=execute_sound order (entries C) x (by simpa [greedy,h] using got)
    exact fun i=>good _ (entry_mem C i)

theorem greedy_complete (C : Chart n d) (order : List (Fin d))
    (h : discover d (List.finRange d) (entries C)=some order) : ∃x,greedy C=some x := by
  obtain ⟨x,g⟩:=execute_complete order (entries C) (discovered _ _ _ _ h)
  exact ⟨x,by simpa [greedy,h] using g⟩

end PhysicalPnp.WiringTernary
