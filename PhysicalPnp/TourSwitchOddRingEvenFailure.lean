import PhysicalPnp.TourSwitchOddRingFailure
import Mathlib.Data.ZMod.Basic

/-! A single exceptional layer multiplies the lane number by four.
All covers in this connected family have even lap sign. Every lap has
a fixed point, so none can supply a tour. The fixed-point obstruction
for a shift of an affine map occurs in Adin–Alon–Roichman's work on
circular sorting. Here it applies to every actual switch history. -/
namespace PhysicalPnp.TourSwitchOddRingEvenFailure

open Equiv Equiv.Perm TourSwitchOddRing TourSwitchLayers
open private head_lap from PhysicalPnp.TourSwitchOddRing

abbrev index (k : ℕ) := 3*k+2

private theorem copTwo (k : ℕ) : Nat.Coprime 2 (side (index k)) := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  unfold side index
  omega

private theorem copThree (k : ℕ) : Nat.Coprime 3 (side (index k)) := by
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  unfold side index
  omega

def double (k : ℕ) : Loc (index k) := (ZMod.unitOfCoprime 2 (copTwo k)).mulLeft

private theorem double_apply (x : Lane (index k)) : double k x=2*x := by
  let u : (Lane (index k))ˣ:=ZMod.unitOfCoprime 2 (copTwo k)
  have two : (u : Lane (index k))=2 := ZMod.coe_unitOfCoprime 2 _
  change (u : Lane (index k))*x=2*x
  rw [two]

def defect (k : ℕ) : Loc (index k) := double k * double k
def layers (k : ℕ) : Base (index k) := Fin.cons (defect k) (fun _=>1)

theorem defect_apply (x : Lane (index k)) : defect k x=4*x := by
  rw [defect,mul_apply,double_apply,double_apply]
  ring

theorem outside_signed (k : ℕ) (negative : Bool) (r : Lane (index k)) :
    ¬∀x,defect k x=(if negative then -x else x)+r := by
  intro form
  have zero:=form 0
  simp [defect_apply] at zero
  subst r
  have one:=form 1
  have nonzero (j : ℕ) (small : 0<j ∧ j<side (index k)) : (j : ZMod (side (index k)))≠0 := by
    rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt small.1 small.2
  cases negative
  · have eq : (4 : Lane (index k))=1 := by simpa [defect_apply] using one
    apply nonzero 3 (by unfold side index; omega)
    change (3 : Lane (index k))=0
    linear_combination eq
  · have eq : (4 : Lane (index k))= -1 := by simpa [defect_apply] using one
    apply nonzero 5 (by unfold side index; omega)
    change (5 : Lane (index k))=0
    linear_combination eq

private theorem tail_shift (xs : List (Loc m)) (legal : ∀q∈xs,q=1 ∨ q=rot m) :
    ∃r : Lane m,∀x,runList xs x=x+r := by
  induction xs with
  | nil => exact ⟨0,fun _=>by simp [runList]⟩
  | cons g gs ih =>
    obtain ⟨r,tail⟩:= ih (fun q h=>legal q (List.mem_cons_of_mem _ h))
    rcases legal g List.mem_cons_self with h|h
    · exact ⟨r,fun x=>by simp only [runList,mul_apply,h,one_apply,tail]⟩
    · exact ⟨1+r,fun x=>by simp only [runList,mul_apply,h,tail,rot,finRotate_succ_apply]; abel⟩

theorem lap_form (k : ℕ) (g : Base (index k)) (legal : ∀i,LocalChoices (layers k i) (g i)) :
    ∃r : Lane (index k),∀x,lap g x=4*x+r := by
  let xs:=List.ofFn (fun i=>g i.succ)
  have plain : ∀q∈xs,q=1 ∨ q=rot (index k) := by
    intro q h
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
    simpa only [layers,Fin.cons_succ,LocalChoices,one_mul] using legal i.succ
  obtain ⟨r,tail⟩:=tail_shift xs plain
  have lap_step (x : Lane (index k)) : lap g x=g 0 x+r := by
    rw [lap_list,List.ofFn_succ,runList,mul_apply]
    exact tail _
  rcases legal 0 with h|h
  · exact ⟨r,fun x=>by rw [lap_step,h]; exact congrArg (·+r) (defect_apply x)⟩
  · refine ⟨4+r,fun x=>?_⟩
    rw [lap_step,h,mul_apply]
    change defect k (rot (index k) x)+r=_
    rw [defect_apply,finRotate_succ_apply]
    ring

private theorem fixed (k : ℕ) (r : Lane (index k)) : ∃x : Lane (index k),4*x+r=x := by
  let u : (Lane (index k))ˣ:=ZMod.unitOfCoprime 3 (copThree k)
  have three : (u : Lane (index k))=3 := ZMod.coe_unitOfCoprime 3 _
  let x : Lane (index k):= -(↑(u⁻¹)*r)
  have cancel : 3*x = -r := by rw [←three]; simp [x,←mul_assoc]
  refine ⟨x,?_⟩
  calc 4*x+r = (3*x+r)+x := by ring
       _ = x := by rw [cancel]; simp

theorem lap_even (k : ℕ) (g : Base (index k)) (legal : ∀i,LocalChoices (layers k i) (g i)) :
    sign (lap g)=1 := by
  rw [lap_sign (layers k) g legal,layers,head_lap,defect,map_mul,Int.units_mul_self]

theorem no_tour (k : ℕ) (e : Fin n ≃ Vertex (index k)) :
    ¬TourSwitchRawBranch.Hamiltonian (matrix e (layers k)) := by
  rintro ⟨q,cover,tour⟩
  obtain ⟨g,eq,legal⟩:=extract _ _ ((transferred _ _ _).1 cover)
  have cycle := (TourSwitchPresentation.conjugate_tour e q).2 tour
  rw [eq,tour_iff] at cycle
  obtain ⟨r,form⟩:=lap_form k g legal
  obtain ⟨x,hx⟩:=fixed k r
  have nontrivial : (Set.univ : Set (Lane (index k))).Nontrivial :=
    ⟨0,Set.mem_univ _,1,Set.mem_univ _,Fin.zero_ne_one⟩
  exact cycle.apply_ne nontrivial (Set.mem_univ x) ((form x).trans hx)

theorem raw_failure (k : ℕ) (e : Fin (n+1) ≃ Vertex (index k)) (hint : Option (List ℕ)) :
    TourSwitchBranch.failureFloor (n+1) (side (index k)) ≤
      (TourSwitchHybrid.reportWith hint (TourSwitchWord.encode (matrix e (layers k)))).work :=
  failed_encoded_floor e _ (no_tour k e) hint

end PhysicalPnp.TourSwitchOddRingEvenFailure
