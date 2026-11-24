import PhysicalPnp.TourSwitchTranslationMotion
import PhysicalPnp.TourSwitchSATSuccessor
import PhysicalPnp.TourSwitchPresentation

/-! A reversible router on a row of clause blocks. At slot zero a fixed
link sends a traveler into the next block. A modular rotation inside each
block is controlled independently of that link. Over a prime number of
slots the full router has one orbit exactly when every rotation is nonzero. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Equiv Equiv.Perm

abbrev Phase (s : ℕ) := Fin (s+1)
abbrev Block (b : ℕ) := Fin (b+1)
abbrev Site (s b : ℕ) := Phase s × Block b

def fiber (p : Block b → Perm (Phase s)) : Perm (Site s b) where
  toFun v := (p v.2 v.1,v.2)
  invFun v := ((p v.2).symm v.1,v.2)
  left_inv v := by simp
  right_inv v := by simp

def rotate (r : Block b → Phase s) : Perm (Site s b) :=
  fiber fun j => (TourSwitchTranslation.Motion.mk false (r j)).perm

theorem rotate_apply (r : Block b → Phase s) (x : Phase s) (j : Block b) :
    rotate r (x,j)=(x+r j,j) := rfl

theorem rotate_add (r t : Block b → Phase s) :
    rotate t * rotate r=rotate (fun j=>r j+t j) := by
  ext ⟨x,j⟩ <;> simp [mul_apply,rotate_apply,add_assoc]

def bridge (s b : ℕ) : Perm (Site s b) where
  toFun v := (v.1,if v.1=0 then finRotate _ v.2 else v.2)
  invFun v := (v.1,if v.1=0 then (finRotate _).symm v.2 else v.2)
  left_inv v := by rcases v with ⟨x,j⟩; by_cases z:x=0 <;> simp [z]
  right_inv v := by rcases v with ⟨x,j⟩; by_cases z:x=0 <;> simp [z]

/-- Traverse the marked link before taking the rotation in the destination block. -/
def router (r : Block b → Phase s) := rotate r * bridge s b

theorem router_apply (r : Block b → Phase s) (x : Phase s) (j : Block b) :
    router r (x,j)=let k:=if x=0 then finRotate _ j else j; (x+r k,k) := rfl

private theorem run_ones {α : Type*} (n : ℕ) :
    TourSwitchLayers.runList (List.replicate n (1 : Perm α))=1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,TourSwitchLayers.runList,ih]

theorem all_one (s b : ℕ) : (router (fun _ : Block b=>(1 : Phase s))).IsCycleOn Set.univ := by
  let g : Phase s → Perm (Block b):=Fin.cons (finRotate _) (fun _=>1)
  have same : router (fun _ : Block b=>(1 : Phase s))=TourSwitchLayers.lift g := by
    apply Equiv.ext
    rintro ⟨x,j⟩
    refine Fin.cases ?_ (fun i=>?_) x <;>
      simp [router_apply,TourSwitchLayers.lift,g,finRotate_succ_apply]
  rw [same,TourSwitchLayers.tour_iff,TourSwitchLayers.lap_list]
  simpa [g,List.ofFn_succ,TourSwitchLayers.runList,run_ones] using TourSwitchSAT.rotation_cycle (b+1)

theorem uniform_units (r : Block b → Phase s) (ok : ∀j,IsUnit (r j)) :
    (router r).IsCycleOn Set.univ := by
  choose u hu using ok
  let e:=fiber (fun j=>(u j).mulLeft)
  have site (x : Phase s) (j : Block b) : e (x,j)=((u j : Phase s)*x,j) := rfl
  have transport (v : Site s b) : router r (e v)=e (router (fun _=>(1 : Phase s)) v) := by
    rcases v with ⟨x,j⟩
    by_cases hx : x=0
    · subst x
      simp [site,router_apply,hu]
    · have nz : (u j : Phase s)*x≠0 := by
        intro h
        apply hx
        apply (u j).mulLeft.injective
        change (u j : Phase s)*x=(u j : Phase s)*0
        simpa using h
      have nr : r j*x≠0 := hu j ▸ nz
      simp [site,router_apply,hx,nr,mul_add,hu]
  have same : router r=e.permCongr (router (fun _ : Block b=>(1 : Phase s))) := by
    apply Equiv.ext
    intro v
    obtain ⟨z,rfl⟩:=e.surjective v
    simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply] using transport z
  rw [same]
  exact (TourSwitchPresentation.conjugate_tour e _).2 (all_one _ _)

theorem zero_fails (r : Block b → Phase s) (hs : 0<s) (j : Block b) (empty : r j=0) :
    ¬(router r).IsCycleOn Set.univ := by
  let a : Phase s:=⟨1,by omega⟩
  have ne : a≠0 := fun h=>by have := congrArg Fin.val h; simp [a] at this
  have fixed : router r (a,j)=(a,j) := by simp [router_apply,ne,empty]
  have nontrivial : (Set.univ : Set (Site s b)).Nontrivial :=
    ⟨(a,j),Set.mem_univ _,(0,j),Set.mem_univ _,fun eq=>ne (congrArg Prod.fst eq)⟩
  exact fun h=>h.apply_ne nontrivial (Set.mem_univ _) fixed

theorem prime_iff (r : Block b → Phase s) (prime : Nat.Prime (s+1)) :
    (router r).IsCycleOn Set.univ ↔ ∀j,r j≠0 := by
  constructor
  · intro tour j zero
    exact zero_fails r (by have := prime.two_le; omega) j zero tour
  · intro alive
    apply uniform_units
    intro j
    have inv : TourSwitchTranslation.inverseTest (r j)=true := by
      apply (TourSwitchTranslation.coprime_iff _).2
      apply (prime.coprime_iff_not_dvd.mpr _).symm
      apply Nat.not_dvd_of_pos_of_lt _ (r j).isLt
      exact Nat.pos_of_ne_zero (fun h=>alive j (Fin.ext h))
    exact (TourSwitchTranslation.inverse_iff _).1 inv

end PhysicalPnp.TourSwitchClauseRouter
