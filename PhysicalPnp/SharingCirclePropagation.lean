import PhysicalPnp.SharingCircleShape
import PhysicalPnp.SharingCircleSeam
import Mathlib.Data.Fintype.Option

/-! A closed partial assignment blocks unrestricted repeated CNF unit
propagation after a three-use variable has been pinned true. Every
remaining raw clause is already satisfied or has two distinct unset sites.
The certificate also works on the unsatisfiable matched seam. -/

namespace PhysicalPnp.SharingCircle.Propagation

open Std.Sat
open private seam_head seam_tail from PhysicalPnp.SharingCircleSeam

def Safe (p : V→Option Bool) (c : CNF.Clause V) : Prop :=
  (∃l∈c,p l.1=some l.2) ∨
  ∃u∈c,∃v∈c,u.1≠v.1 ∧ p u.1=none ∧ p v.1=none

def quiet : Option Bool→Option Bool→Option Bool→Bool
  | some true,some false,some false | some false,some true,some false | some false,some false,some true => true
  | none,none,none | some false,none,none | none,some false,none | none,none,some false => true
  | _,_,_=>false

private def ports (t : Triple V) (i : Fin 3) := match i.val with | 0=>t.a | 1=>t.b | _=>t.c
private def canon : Triple (Fin 3) := ⟨0,1,2⟩

private theorem local_safe (p : V→Option Bool) (t : Triple V) (distinct : t.sites.Nodup)
    (ok : quiet (p t.a) (p t.b) (p t.c)=true) : ∀c∈t.rows,Safe p c := by
  classical
  have chart : ∀ q : Fin 3→Option Bool,quiet (q 0) (q 1) (q 2)=true → ∀c∈canon.rows,Safe q c := by
    unfold Safe canon Triple.rows
    decide +kernel
  have apart : t.a≠t.b ∧ t.a≠t.c ∧ t.b≠t.c := by simpa [Triple.sites,and_assoc] using distinct
  have inj : Function.Injective (ports t) := by
    intro i j equal
    fin_cases i <;> fin_cases j <;> simp only [ports] at equal <;> first
      | rfl | exact (apart.1 equal).elim | exact (apart.1 equal.symm).elim
      | exact (apart.2.1 equal).elim | exact (apart.2.1 equal.symm).elim
      | exact (apart.2.2 equal).elim | exact (apart.2.2 equal.symm).elim
  have base:=chart (p ∘ ports t) ok
  have maps : t.rows=canon.rows.relabel (ports t) := rfl
  intro c entered
  rw [maps] at entered
  obtain ⟨d,mem,rfl⟩:=List.mem_map.mp entered
  rcases base d mem with ⟨l,lm,on_⟩|⟨u,um,v,vm,apart,a,b⟩
  · exact Or.inl ⟨_,List.mem_map_of_mem (f:=fun l : Fin 3×Bool=>(ports t l.1,l.2)) lm,on_⟩
  · exact Or.inr ⟨_,List.mem_map_of_mem (f:=fun l : Fin 3×Bool=>(ports t l.1,l.2)) um,
      _,List.mem_map_of_mem (f:=fun l : Fin 3×Bool=>(ports t l.1,l.2)) vm,
      fun eq=>apart (inj eq),a,b⟩

private def xAt (t : ℕ) : Option Bool :=
  if t=3 then some true else if t=1 ∨ t=2 ∨ t=4 then some false else none
private def zAt (t : ℕ) : Option Bool :=
  if t=3 then some true else if t=4 ∨ t=5 then some false else none
private def auxAt (t : ℕ) : Option Bool := if t=3 then some false else none

def snapshot (u : Site n) : Option Bool :=
  match u.2.val with | 0=>xAt u.1.val | 1=>zAt u.1.val | _=>auxAt u.1.val

private theorem step_cases (i : Fin n) :
    (rot n i).val=i.val+1 ∨ ((rot n i).val=0 ∧ i.val+1=n) := by
  cases n with
  | zero=>exact i.elim0
  | succ t=>
    rw [rot,coe_finRotate]
    split_ifs with last
    · subst i; simp
    · exact Or.inl rfl

private theorem local_table : ∀t : Fin 8,
    quiet (xAt t.val) (xAt (t.val+1)) (zAt (t.val+2))=true ∧
    quiet (xAt t.val) (auxAt t.val) (auxAt t.val)=true ∧
    quiet (zAt t.val) (auxAt t.val) (auxAt t.val)=true := by decide +kernel

private theorem frame_quiet (n : ℕ) (long : 12≤n) (P : Order n)
    (far : ∀i,(P i).val=i.val ∨ (8≤i.val ∧ 8≤(P i).val)) (j : Junction n) :
    let t:=triple (rot n) (P.trans (straight n)) j
    quiet (snapshot t.a) (snapshot t.b) (snapshot t.c)=true := by
  obtain ⟨i,c⟩:=j
  have e₁:=step_cases i
  have e₂:=step_cases (P i)
  have e₃:=step_cases (rot n (P i))
  have pos:=far i
  by_cases small:i.val<8
  · obtain ⟨win,src,dst⟩:=local_table ⟨i.val,small⟩
    have first : (rot n i).val=i.val+1:=by omega
    have last : (rot n (rot n (P i))).val=i.val+2:=by omega
    fin_cases c
    · change quiet (xAt i.val) (xAt (rot n i).val) (zAt (rot n (rot n (P i))).val)=true
      rwa [first,last]
    · exact src
    · exact dst
  · have x (j : ℕ) (h : j=0 ∨ 8≤j) : xAt j=none:=by unfold xAt; split_ifs <;> first | rfl | omega
    have z (j : ℕ) (h : j≤1 ∨ 8≤j) : zAt j=none:=by unfold zAt; split_ifs <;> first | rfl | omega
    have aux : auxAt i.val=none:=by simp [auxAt,show i.val≠3 by omega]
    have xi:=x i.val (by omega)
    have zi:=z i.val (by omega)
    fin_cases c
    · change quiet (xAt i.val) (xAt (rot n i).val) (zAt (rot n (rot n (P i))).val)=true
      rw [xi,x _ (by omega),z _ (by omega)]; rfl
    · change quiet (xAt i.val) (auxAt i.val) (auxAt i.val)=true
      rw [xi,aux]; rfl
    · change quiet (zAt i.val) (auxAt i.val) (auxAt i.val)=true
      rw [zi,aux]; rfl

private theorem clauses (e σ : Order n) (free : ∀i,e i≠i)
    (local_ : ∀j,let t:=triple e σ j; quiet (snapshot t.a) (snapshot t.b) (snapshot t.c)=true) :
    ∀c∈formula e σ,Safe snapshot c := by
  intro c h
  obtain ⟨i,_,inside⟩:=List.mem_flatMap.mp h
  simp only [block,List.mem_append] at inside
  rcases inside with (a|a)|a
  · exact local_safe _ _ (proper_triples e σ free (i,0)) (local_ (i,0)) c a
  · exact local_safe _ _ (proper_triples e σ free (i,1)) (local_ (i,1)) c a
  · exact local_safe _ _ (proper_triples e σ free (i,2)) (local_ (i,2)) c a

theorem straight_safe (n : ℕ) (long : 12≤n) : ∀c∈formula (rot n) (straight n),Safe snapshot c :=
  clauses _ _ (rot_free _ (by omega)) (frame_quiet n long (.refl _) (fun _=>Or.inl rfl))

theorem twisted_safe (m : ℕ) (long : 9≤m) : ∀c∈formula (rot (m+3)) (twisted m),Safe snapshot c := by
  apply clauses _ _ (rot_free _ (by omega))
  apply frame_quiet (m+3) (by omega) (seam m)
  intro i
  obtain ⟨p,rfl⟩:=(@finSumFinEquiv m 3).surjective i
  cases p with
  | inl j=>exact Or.inl (congrArg Fin.val (seam_head j))
  | inr j=>
    change _ ∨ (8≤(Fin.natAdd m j).val ∧ 8≤(seam m (Fin.natAdd m j)).val)
    rw [seam_tail]
    exact Or.inr ⟨by change 8≤m+j.val; omega,by change 8≤m+(rot 3 j).val; omega⟩

/-- Any order and number of ordinary CNF unit propagations. The premise
for a new literal requires every different literal in the row to be false. -/
inductive Derived (F : CNF V) (seed : V→Option Bool) : V→Bool→Prop
  | initial {v b} (h : seed v=some b) : Derived F seed v b
  | unit {c l} (row : c∈F) (chosen : l∈c) (others : ∀r∈c,r≠l→Derived F seed r.1 (!r.2)) :
      Derived F seed l.1 l.2

def Refines (p q : V→Option Bool) := ∀v b,p v=some b → q v=some b

theorem bounds_derivation (F : CNF V) (seed q : V→Option Bool)
    (extends_ : Refines seed q) (stable : ∀c∈F,Safe q c) {v b} (d : Derived F seed v b) :
    q v=some b := by
  induction d with
  | initial known=>exact extends_ _ _ known
  | @unit c l row _ _ ih=>
    rcases stable c row with ⟨a,mem,on_⟩|⟨u,um,t,tm,apart,offU,offT⟩
    · by_cases same:a=l
      · exact same ▸ on_
      · have bad:=(Option.some.inj (on_.symm.trans (ih a mem same)))
        exact ((show ∀b : Bool,b≠!b from by decide) _ bad).elim
    · by_cases same:u=l
      · have distinct : t≠l:=fun eq=>apart (congrArg Prod.fst (same.trans eq.symm))
        have lost:=ih t tm distinct
        rw [offT] at lost
        contradiction
      · have:=ih u um same
        rw [offU] at this
        contradiction

def origin (m : ℕ) : Site (m+12) := data ⟨3,by omega⟩
def seed (m : ℕ) (u : Site (m+12)) : Option Bool := if u=origin m then some true else none

theorem includes_seed (m : ℕ) : Refines (seed m) snapshot := by
  intro u b init
  by_cases eq:u=origin m
  · subst u; simpa [seed,origin,snapshot,xAt,data] using init
  · simp [seed,eq] at init

/-- Only nine explicitly numbered public variables can ever be assigned
by the full propagation closure of this one pin. -/
theorem support (u : Site n) : snapshot u≠none ↔ (finProdFinEquiv u).val∈[4,8,12,16,13,17,21,14,15] := by
  obtain ⟨j,t⟩:=u
  change snapshot (j,t)≠none ↔ (t.val+4*j.val)∈_
  fin_cases t <;> simp [snapshot,xAt,zAt,auxAt] <;> first | omega | (split_ifs <;> simp_all <;> omega)

theorem no_conflict (F : CNF V) (p q : V→Option Bool) (refines : Refines p q) (stable : ∀c∈F,Safe q c) :
    ¬∃c∈F,∀l∈c,Derived F p l.1 (!l.2) := by
  rintro ⟨c,h,contradicts⟩
  rcases stable c h with ⟨a,mem,on_⟩|⟨u,mem,_,_,_,off,_⟩
  · have x:=bounds_derivation F p q refines stable (contradicts a mem)
    have impossible:=Option.some.inj (on_.symm.trans x)
    exact (show ∀b : Bool,b≠!b from by decide) _ impossible
  · have x:=bounds_derivation F p q refines stable (contradicts u mem)
    rw [off] at x
    contradiction

end PhysicalPnp.SharingCircle.Propagation
