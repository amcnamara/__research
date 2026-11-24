import PhysicalPnp.TourSwitchClauseProgram

/-! Exact stationary records for a clause router. The marked sites have
one common value, as do all slots reached by a nonzero generating turn.
Every nonzero slot of a stopped block is a separate fixed point. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Equiv Equiv.Perm

variable {A : Type*}

abbrev Stationary {V : Type*} (p : Perm V) (A : Type*) := {f : V→A // ∀v, f (p v)=f v}

abbrev Dead (r : Block b→Phase s) := Fin s × {j : Block b // r j=0}

def sector (r : Block b→Phase s) (v : Site s b) : Option (Dead r) :=
  Fin.cases none (fun i=>if h : r v.2=0 then some (i,⟨_,h⟩) else none) v.1

def representative (r : Block b→Phase s) : Option (Dead r)→Site s b
  | none => (0,0)
  | some (i,j) => (i.succ,j.1)

theorem sector_representative (r : Block b→Phase s) (u : Option (Dead r)) :
    sector r (representative r u)=u := by
  rcases u with _ | ⟨i,j,h⟩
  · rfl
  · simp [sector,representative,h]

theorem dead_fixed (r : Block b→Phase s) (u : Dead r) :
    router r (representative r (some u))=representative r (some u) := by
  rcases u with ⟨i,j,h⟩
  simp [representative,router_apply,Fin.succ_ne_zero,h]

private theorem active_sector (r : Block b→Phase s) {j : Block b} (on_ : r j≠0) (x : Phase s) :
    sector r (x,j)=none := by
  refine Fin.cases ?_ (fun i=>?_) x <;> simp [sector,on_]

theorem sector_step (r : Block b→Phase s) (v : Site s b) : sector r (router r v)=sector r v := by
  obtain ⟨x,j⟩ := v
  refine Fin.cases ?_ (fun i=>?_) x
  · let k:=finRotate (b+1) j
    change sector r (router r (0,j))=none
    have step : router r (0,j)=(r k,k) := by simp [router_apply,k]
    rw [step]
    by_cases off : r k=0
    · rw [off]; rfl
    · exact active_sector r off _
  · by_cases off : r j=0
    · rw [show router r (i.succ,j)=(i.succ,j) from dead_fixed r (i,⟨j,off⟩)]
    · simp [router_apply,Fin.succ_ne_zero,active_sector r off]

/-- An invariant along every arrow of a finite permutation except possibly
one is invariant along the last arrow as well. -/
private theorem fill_missing {X A : Type*} [Fintype X] (p : Perm X) (u : X) (f : X→A)
    (off : ∀x, x≠u→f (p x)=f x) : ∀x, f (p x)=f x := by
  classical
  intro v
  by_cases ex : v=u
  · subst v
    let w (x : X) : ℕ := if f x=f u then 1 else 0
    have total := Equiv.sum_comp p w
    have rest : (∑x∈Finset.univ.erase u,w (p x))=∑x∈Finset.univ.erase u,w x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [w,off x (Finset.mem_erase.mp hx).1]
    rw [←Finset.sum_erase_add _ (fun x=>w (p x)) (Finset.mem_univ u),
      ←Finset.sum_erase_add _ w (Finset.mem_univ u),rest] at total
    have one : w (p u)=1 := by simpa [w] using Nat.add_left_cancel total
    simpa [w] using one
  · exact off v ex

private theorem same_value {X A : Type*} [Fintype X] (p : Perm X) (f : X→A)
    (stable : ∀x,f (p x)=f x) {x y : X} (join : p.SameCycle x y) : f y=f x := by
  obtain ⟨k,rfl⟩ := join.exists_nat_pow_eq
  clear join
  induction k with
  | zero => rfl
  | succ n ih => rw [pow_succ',mul_apply,stable,ih]

/-- A record is determined by the value at the sentinel port and by its
values at the explicitly indexed fixed points. -/
theorem stationary_value (r : Block b→Phase s) (generates : ∀j,r j≠0→IsUnit (r j))
    (f : Site s b→A) (stable : ∀v,f (router r v)=f v) (v : Site s b) :
    f v=f (representative r (sector r v)) := by
  have localStep (j : Block b) (x : Phase s) : f (x+r j,j)=f (x,j) := by
    apply fill_missing (TourSwitchTranslation.Motion.perm ⟨false,r j⟩) 0 (fun t=>f (t,j)) _ x
    intro t ht
    simpa [TourSwitchTranslation.Motion.perm,TourSwitchTranslation.signed,router_apply,ht] using stable (t,j)
  have outer (j : Block b) : f (0,finRotate (b+1) j)=f (0,j) := by
    have h:=stable (0,j)
    simp only [router_apply,if_true,zero_add] at h
    have missing := localStep (finRotate (b+1) j) 0
    rw [zero_add] at missing
    exact missing.symm.trans h
  have port (j : Block b) : f (0,j)=f (0,0) := same_value _ (fun i=>f (0,i)) outer
    ((TourSwitchSAT.rotation_cycle (b+1)).2 (Set.mem_univ 0) (Set.mem_univ j))
  obtain ⟨x,j⟩ := v
  refine Fin.cases (port j) (fun i=>?_) x
  by_cases off : r j=0
  · simp [sector,representative,off]
  · rw [active_sector r off]
    have rotation := (TourSwitchTranslation.rotation_iff (r j)).2
      ((TourSwitchTranslation.inverse_iff _).2 (generates j off))
    exact (same_value _ (fun t=>f (t,j)) (localStep j)
      (rotation.2 (Set.mem_univ 0) (Set.mem_univ i.succ))).trans (port j)

theorem sameCycle_sector (r : Block b→Phase s) (generates : ∀j,r j≠0→IsUnit (r j)) (v w : Site s b) :
    (router r).SameCycle v w ↔ sector r v=sector r w := by
  constructor
  · intro same
    exact (same_value _ _ (sector_step r) same).symm
  · intro common
    let f : Site s b→Prop := (router r).SameCycle v
    have stable (x) : f (router r x)=f x := propext sameCycle_apply_right
    have eq : f v=f w := (stationary_value r generates f stable v).trans
      ((congrArg (fun k=>f (representative r k)) common).trans (stationary_value r generates f stable w).symm)
    exact eq.mp (SameCycle.rfl : (router r).SameCycle v v)

def orbitEquiv (r : Block b→Phase s) (generates : ∀j,r j≠0→IsUnit (r j)) :
    Quotient (SameCycle.setoid (router r)) ≃ Option (Dead r) where
  toFun := Quotient.lift (sector r) (fun v w h=>(sameCycle_sector r generates v w).1 h)
  invFun u := Quotient.mk _ (representative r u)
  left_inv := Quotient.ind (fun _=>Quotient.sound ((sameCycle_sector r generates _ _).2 (sector_representative r _)))
  right_inv := sector_representative r

def recordEquiv (r : Block b→Phase s) (generates : ∀j,r j≠0→IsUnit (r j)) (A : Type*) :
    Stationary (router r) A ≃ A × (Dead r→A) where
  toFun f := (f.1 (0,0), fun u=>f.1 (representative r (some u)))
  invFun ab := ⟨fun v=>(sector r v).elim ab.1 ab.2, fun v=>congrArg (fun k=>Option.elim k ab.1 ab.2) (sector_step r v)⟩
  left_inv f := by
    apply Subtype.ext
    funext v
    change (sector r v).elim (f.1 (0,0)) (fun u=>f.1 (representative r (some u)))=f.1 v
    rw [stationary_value r generates f.1 f.2 v]
    cases sector r v <;> rfl
  right_inv ab := by
    refine Prod.ext ?_ ?_
    · rfl
    · funext u
      change (sector r (representative r (some u))).elim ab.1 ab.2=_
      rw [sector_representative]
      rfl

theorem orbit_count (r : Block b→Phase s) (generates : ∀j,r j≠0→IsUnit (r j)) :
    Nat.card (Quotient (SameCycle.setoid (router r)))=1+s*Fintype.card {j // r j=0} := by
  rw [Nat.card_congr (orbitEquiv r generates),Nat.card_eq_fintype_card]
  simp [Dead,add_comm]

theorem record_count (r : Block b→Phase s) (generates : ∀j,r j≠0→IsUnit (r j)) (A : Type*) [Fintype A] :
    Nat.card (Stationary (router r) A)=(Fintype.card A)^(1+s*Fintype.card {j // r j=0}) := by
  rw [Nat.card_congr (recordEquiv r generates A),Nat.card_eq_fintype_card]
  simp [Dead,pow_add]

end PhysicalPnp.TourSwitchClauseRouter
