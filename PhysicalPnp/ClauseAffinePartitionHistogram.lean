import PhysicalPnp.ClauseAffinePartition
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff

/-! Materialize the entire integer energy histogram without enumerating
the assignments. Each site writes one new vector. Its two possible bit
values contribute separately, including when their charges coincide. -/

namespace PhysicalPnp.ClauseAffinePartition

open Polynomial
open LocalReferenceSpin (Formula)
open EqualityChainCut (violations)
open ClauseEnergyPolynomial (affine? table coeff unary choice)
open ClauseViolationMoments (Pins Extends)

structure Move where
  allowed : Bool
  charge : ℕ
  deriving Repr

abbrev Site := Move × Move
abbrev Levels (m : ℕ) := Vector ℕ (m+1)

structure Histogram (m : ℕ) where
  levels : Levels m
  writes : ℕ
  deriving Repr

/-- Compile the sparse table once and materialize its n unary coefficients.
The minimum assignment and the independent site records share this vector. -/
def prepare (F : Formula n) (pins : Pins n) : ℕ × List Site :=
  let t := table F
  let w := Vector.ofFn (fun i : Fin n => coeff t {i})
  let opt := fun i : Fin n => decide (w[i.val]<0)
  let move := fun (i : Fin n) (v : Bool) =>
    (⟨permits pins i v,if v=opt i then 0 else w[i.val].natAbs⟩ : Move)
  (violations F opt,List.ofFn (fun i => (move i false,move i true)))

def site (F : Formula n) (pins : Pins n) (i : Fin n) : Site :=
  (⟨permits pins i false,penalty F i false⟩,⟨permits pins i true,penalty F i true⟩)

theorem prepare_eq (F : Formula n) (pins : Pins n) :
    prepare F pins=(floorEnergy F,List.ofFn (site F pins)) := by
  simp only [prepare,Vector.getElem_ofFn,Fin.eta]
  rfl

private def readShift (prev : Levels m) (j : Fin (m+1)) (s : Move) : ℕ :=
  if s.allowed && decide (s.charge≤j.val) then
    prev[j.val-s.charge]'((Nat.sub_le ..).trans_lt j.isLt)
  else 0

/-- Both reads access the same already-filled vector. -/
def build (m floor : ℕ) : List Site→Histogram m
  | [] => ⟨Vector.ofFn (fun j => if j.val=floor then 1 else 0),m+1⟩
  | s::ss =>
    let prev := build m floor ss
    let next := Vector.ofFn (fun j => readShift prev.levels j s.1+readShift prev.levels j s.2)
    ⟨next,prev.writes+(m+1)⟩

def histogram (F : Formula n) (pins : Pins n := []) : Histogram F.length :=
  let p := prepare F pins
  build F.length p.1 p.2

private noncomputable def factor (s : Site) : ℕ[X] :=
  localTerm s.1.allowed s.1.charge X+localTerm s.2.allowed s.2.charge X

private noncomputable def generating (floor : ℕ) (ss : List Site) : ℕ[X] :=
  X^floor*(ss.map factor).prod

private theorem shift_coeff (prev : Levels m) (p : ℕ[X])
    (matchRow : ∀ j : Fin (m+1),prev[j.val]=p.coeff j.val) (j : Fin (m+1)) (s : Move) :
    readShift prev j s=(p*localTerm s.allowed s.charge X).coeff j.val := by
  cases allowed : s.allowed
  · simp [readShift,localTerm,allowed]
  · by_cases reach : s.charge≤j.val
    · simpa only [readShift,localTerm,allowed,if_true,Bool.true_and,reach,decide_true,ite_true,
        coeff_mul_X_pow',Fin.val_mk] using matchRow ⟨j.val-s.charge,(Nat.sub_le ..).trans_lt j.isLt⟩
    · simp [readShift,localTerm,allowed,reach,coeff_mul_X_pow']

private theorem build_coeff (m floor : ℕ) (ss : List Site) (j : Fin (m+1)) :
    (build m floor ss).levels[j.val]=(generating floor ss).coeff j.val := by
  induction ss generalizing j with
  | nil => simp [build,generating,coeff_X_pow]
  | cons s ss ih =>
    have rec : generating floor (s::ss) = generating floor ss*factor s := by
      simp [generating,mul_comm,mul_left_comm,mul_assoc]
    rw [rec]
    change (Vector.ofFn (fun t : Fin (m+1) =>
      readShift (build m floor ss).levels t s.1+readShift (build m floor ss).levels t s.2))[j.val]=_
    simp only [Vector.getElem_ofFn,Fin.eta,factor,mul_add,coeff_add]
    exact congrArg₂ (·+·) (shift_coeff _ _ ih j s.1) (shift_coeff _ _ ih j s.2)

theorem cell_writes (F : Formula n) (pins : Pins n) :
    (histogram F pins).writes=(n+1)*(F.length+1) := by
  have writes (m floor : ℕ) (ss : List Site) : (build m floor ss).writes=(ss.length+1)*(m+1) := by
    induction ss with
    | nil => simp [build]
    | cons s l ih => simp only [build,ih,List.length_cons]; ring
  rw [histogram,prepare_eq,writes,List.length_ofFn]

noncomputable def spectrum (F : Formula n) (pins : Pins n) : ℕ[X] :=
  ∑ a : Fin n→Bool,if Extends pins a then X^(violations F a) else 0

theorem histogram_coeff (F : Formula n) (aff : affine? F=true) (pins : Pins n) (j : Fin (F.length+1)) :
    (histogram F pins).levels[j.val]=(spectrum F pins).coeff j.val := by
  rw [histogram,prepare_eq,build_coeff]
  apply congrArg (fun p : ℕ[X]=>p.coeff j.val)
  symm
  rw [spectrum,pinned F aff pins]
  simp [generating,List.map_ofFn,List.prod_ofFn,Function.comp_def,factor,site]

def atLevel (F : Formula n) (pins : Pins n) (e : ℕ) :=
  Finset.univ.filter (fun a : Fin n→Bool => Extends pins a ∧ violations F a=e)

theorem histogram_count (F : Formula n) (aff : affine? F=true) (pins : Pins n) (j : Fin (F.length+1)) :
    (histogram F pins).levels[j.val]=(atLevel F pins j).card := by
  rw [histogram_coeff F aff,spectrum,Polynomial.finset_sum_coeff,atLevel,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ok : Extends pins a <;> simp [ok,coeff_X_pow,eq_comm]

theorem cell_bound (F : Formula n) (aff : affine? F=true) (pins : Pins n) (j : Fin (F.length+1)) :
    (histogram F pins).levels[j.val]≤2^n := by
  rw [histogram_count F aff]
  exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_fun])

def floorIndex (F : Formula n) : Fin (F.length+1) :=
  ⟨floorEnergy F,Nat.lt_succ_of_le (HotReadout.violations_le F _)⟩

theorem ground_count (F : Formula n) (aff : affine? F=true) (pins : Pins n) :
    (histogram F pins).levels[(floorIndex F).val]=(atLevel F pins (floorEnergy F)).card :=
  histogram_count F aff pins (floorIndex F)

theorem zero_count (F : Formula n) (aff : affine? F=true) (pins : Pins n) :
    (histogram F pins).levels[0]=(Finset.univ.filter
      (fun a : Fin n→Bool => Extends pins a ∧ F.eval a=true)).card := by
  have h := histogram_count F aff pins (0 : Fin (F.length+1))
  have zero (a : Fin n→Bool) : violations F a=0 ↔ F.eval a=true := HotReadout.violations_zero F a
  simpa only [atLevel,Fin.val_zero,zero] using h

/-- A pin may exclude every absolute minimizer. Each factor counts the
zero-charge allowed values at one coordinate, including both values when tied. -/
theorem pinned_ground (F : Formula n) (aff : affine? F=true) (pins : Pins n) :
    (histogram F pins).levels[(floorIndex F).val]=
      ∏ i,(localTerm (permits pins i false) (penalty F i false) (0 : ℕ)+
        localTerm (permits pins i true) (penalty F i true) 0) := by
  rw [ground_count F aff,atLevel,Finset.card_filter]
  have h := independent 0 (penalty F) pins (0 : ℕ)
  simp only [zero_add,pow_zero,one_mul] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro a _
  rw [normal F aff,zero_pow_eq]
  by_cases ok : Extends pins a <;> simp [ok]

/-- Without pins, every zero unary coefficient gives one independent binary
choice in the ground space, even when the minimum energy is positive. -/
theorem ground_degeneracy (F : Formula n) (aff : affine? F=true) :
    (histogram F []).levels[(floorIndex F).val]=
      2^(Finset.univ.filter (fun i : Fin n=>gap F i=0)).card := by
  have site_count (i : Fin n) :
      localTerm (permits [] i false) (penalty F i false) (0 : ℕ)+
      localTerm (permits [] i true) (penalty F i true) 0=(if gap F i=0 then 2 else 1) := by
    cases h : choice F i <;> by_cases w : gap F i=0 <;> simp [permits,penalty,localTerm,h,w,zero_pow_eq]
  rw [pinned_ground F aff]
  simp_rw [site_count]
  rw [← Finset.prod_const]
  exact (Finset.prod_filter (fun i : Fin n=>gap F i=0) (fun _ => (2 : ℕ))).symm

/-- Every cell during execution fits in one more binary digit than the
number of already processed sites. This includes inconsistent pins. -/
theorem register_bound (m floor : ℕ) (ss : List Site) (j : Fin (m+1)) :
    (build m floor ss).levels[j.val]<2^(ss.length+1) := by
  have size (rs : List Site) (k : Fin (m+1)) : (build m floor rs).levels[k.val]≤2^rs.length := by
    induction rs generalizing k with
    | nil => simp only [build,Vector.getElem_ofFn,List.length_nil,pow_zero]; split <;> decide
    | cons s rs ih =>
      have shifted (v : Move) : readShift (build m floor rs).levels k v≤2^rs.length := by
        unfold readShift
        split
        · exact ih ⟨k.val-v.charge,(Nat.sub_le ..).trans_lt k.isLt⟩
        · exact Nat.zero_le _
      change (Vector.ofFn (fun t : Fin (m+1) =>
        readShift (build m floor rs).levels t s.1+readShift (build m floor rs).levels t s.2))[k.val]≤_
      simp only [Vector.getElem_ofFn,Fin.eta,List.length_cons,pow_succ]
      have h0 := shifted s.1
      have h1 := shifted s.2
      omega
  exact (size ss j).trans_lt (by simp [pow_succ])

private def levelIndex (F : Formula n) (x : Fin n→Bool) : Fin (F.length+1) :=
  ⟨violations F x,Nat.lt_succ_of_le (HotReadout.violations_le F x)⟩

/-- A single histogram gives the exact sum of any observable of energy. -/
theorem weighted_read [AddCommMonoid R] (F : Formula n) (aff : affine? F=true)
    (pins : Pins n) (f : ℕ→R) :
    (∑ j : Fin (F.length+1),(histogram F pins).levels[j.val] • f j.val)=
      ∑ a : Fin n→Bool,if Extends pins a then f (violations F a) else 0 := by
  let pool := Finset.univ.filter (fun a : Fin n→Bool => Extends pins a)
  have fiber (j : Fin (F.length+1)) :
      pool.filter (fun a=>levelIndex F a=j)=atLevel F pins j.val := by
    ext a
    simp [pool,atLevel,levelIndex,Fin.ext_iff]
  have maps : ∀ a∈pool,levelIndex F a∈(Finset.univ : Finset (Fin (F.length+1))) :=
    fun _ _=>Finset.mem_univ _
  calc
    _ = ∑ j : Fin (F.length+1),∑ _a∈pool.filter (fun a=>levelIndex F a=j), f j.val := by
      apply Finset.sum_congr rfl
      intro j _
      rw [fiber,histogram_count F aff,Finset.sum_const]
    _ = ∑ a∈pool,f (levelIndex F a).val :=
      Finset.sum_fiberwise_of_maps_to' maps (fun j=>f j.val)
    _ = _ := by simp [pool,Finset.sum_filter,levelIndex]

theorem moment_read (F : Formula n) (aff : affine? F=true) (pins : Pins n) (k : ℕ) :
    (∑ j : Fin (F.length+1),(histogram F pins).levels[j.val]*j.val^k)=
      ClauseViolationMoments.moment F pins k := by
  rw [ClauseViolationMoments.moment_eq]
  simpa only [nsmul_eq_mul] using weighted_read F aff pins (fun e=>e^k)

theorem partition_read [CommSemiring R] (F : Formula n) (aff : affine? F=true)
    (pins : Pins n) (z : R) :
    (∑ j : Fin (F.length+1),((histogram F pins).levels[j.val]:R)*z^j.val)=
      ∑ a : Fin n→Bool,if Extends pins a then z^(violations F a) else 0 := by
  simpa only [nsmul_eq_mul] using weighted_read F aff pins (fun e=>z^e)

/-- A two-clause cancellation leaves one free site. Pinning and contradictory
pins exercise both branches of the same executable table. -/
theorem cancellation_control :
    (histogram ClauseEnergyPolynomial.cancelling []).levels.toList=[2,2,0] ∧
    (histogram ClauseEnergyPolynomial.cancelling [(0,true)]).levels.toList=[2,0,0] ∧
    (histogram ClauseEnergyPolynomial.cancelling [(0,false),(0,true)]).levels.toList=[0,0,0] := by
  decide

end PhysicalPnp.ClauseAffinePartition
