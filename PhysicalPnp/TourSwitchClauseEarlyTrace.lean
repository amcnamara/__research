import PhysicalPnp.TourSwitchClauseFrequency
import PhysicalPnp.TourSwitchClauseStationaryPair
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Every non-stopped site of the router is in a single orbit, whose
marked ports include one site from each source row. Positive powers below
that orbit length fix exactly the unmarked slots in stopped blocks. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Equiv Equiv.Perm Std.Sat PermutationPrimitiveWave

def mainSites (r : Block b→Phase s) := Finset.univ.filter (fun v=>sector r v=none)

theorem main_cycle (r : Block b→Phase s) (gen : ∀j,r j≠0→IsUnit (r j)) :
    (router r).IsCycleOn (↑(mainSites r)) := by
  have mem (v) : v∈mainSites r ↔ sector r v=none := by simp [mainSites]
  refine ⟨(router r).bijOn (fun v=>(mem _).trans ((sector_step r v) ▸ (mem v).symm)),?_⟩
  intro x hx y hy
  exact (sameCycle_sector r gen x y).2 ((mem x).1 hx |>.trans ((mem y).1 hy).symm)

private theorem single_sector (r : Block b→Phase s) (v : Site s b) (u : Dead r) (tag : sector r v=some u) :
    v=representative r (some u) := by
  obtain ⟨x,j⟩:=v
  induction x using Fin.cases with
  | zero => simp [sector] at tag
  | succ i =>
    by_cases stop : r j=0
    · have eq : (i,⟨j,stop⟩)=u := by simpa [sector,stop] using tag
      subst u
      rfl
    · simp [sector,stop] at tag

private def deadEmbed (r : Block b→Phase s) : Dead r ↪ Site s b where
  toFun u := representative r (some u)
  inj' := fun _ _ eq=>Option.some.inj (by simpa only [sector_representative] using congrArg (sector r) eq)

theorem exterior (r : Block b→Phase s) : (mainSites r)ᶜ=Finset.univ.map (deadEmbed r) := by
  ext v
  simp only [Finset.mem_compl,mainSites,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
  constructor
  · intro ne
    cases tag : sector r v with
    | none => contradiction
    | some u => exact ⟨u,(single_sector r v u tag).symm⟩
  · rintro ⟨u,rfl⟩
    change sector r (representative r (some u))≠none
    simp [sector_representative]

theorem main_partition (r : Block b→Phase s) :
    (mainSites r).card+Fintype.card (Dead r)=states s b := by
  have eq:=Finset.card_add_card_compl (mainSites r)
  rw [exterior,Finset.card_map,Finset.card_univ] at eq
  simpa only [site_card] using eq

def returnSites {V : Type*} [Fintype V] [DecidableEq V] (p : Perm V) (k : ℕ) :=
  Finset.univ.filter (fun v=>(p^k) v=v)

/-- Includes the identity power. If the long orbit returns, all sites do. -/
theorem returns_router (r : Block b→Phase s) (gen : ∀j,r j≠0→IsUnit (r j)) (k : ℕ) :
    (returnSites (router r) k).card=if (mainSites r).card∣k then states s b else Fintype.card (Dead r) := by
  have outside (v : Site s b) (h : v∉mainSites r) : (router r ^k) v=v := by
    have mem : v∈Finset.univ.map (deadEmbed r) := (exterior r) ▸ (Finset.mem_compl.mpr h)
    obtain ⟨u,_,rfl⟩:=Finset.mem_map.mp mem
    exact (show Function.IsFixedPt (router r) (representative r (some u)) from dead_fixed r u).perm_pow k
  by_cases whole : (mainSites r).card∣k
  · rw [if_pos whole]
    have all_ : returnSites (router r) k=Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,if inside : v∈mainSites r then
        ((main_cycle r gen).pow_apply_eq inside).2 whole else outside v inside⟩
    simp [all_,site_card]
  · rw [if_neg whole]
    have only : returnSites (router r) k=(mainSites r)ᶜ := by
      ext v
      simp only [returnSites,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
      exact ⟨fun h inside=>whole (((main_cycle r gen).pow_apply_eq inside).1 h),outside v⟩
    rw [only,exterior,Finset.card_map,Finset.card_univ]

theorem main_size (F : CNF (Fin n)) (a : Fin n→Bool) :
    (mainSites (countRow (slots F) F a)).card+slots F*EqualityChainCut.violations F a=D F := by
  simpa [Dead,failed_blocks F a _ (slot_large F) (slot_prime F).two_le,D] using
    main_partition (countRow (slots F) F a)

theorem main_min (F : CNF (Fin n)) (a : Fin n→Bool) :
    F.length+1+slots F≤(mainSites (countRow (slots F) F a)).card := by
  have eq:=main_size F a
  have le : EqualityChainCut.violations F a≤F.length:=List.length_filter_le _ _
  have slack:=Nat.mul_le_mul_left (slots F) le
  unfold D states at eq
  nlinarith

theorem returns_short (F : CNF (Fin n)) (a : Fin n→Bool) (k : ℕ) (pos : 0<k)
    (early : k<F.length+1+slots F) :
    (returnSites (program (slots F) F a) k).card=slots F*EqualityChainCut.violations F a := by
  rw [program_eq,returns_router _ (prime_generates _ (slot_prime F))]
  have small:=early.trans_le (main_min F a)
  rw [if_neg (Nat.not_dvd_of_pos_of_lt pos small)]
  simp [Dead,failed_blocks F a _ (slot_large F) (slot_prime F).two_le]

end PhysicalPnp.TourSwitchClauseRouter
