import PhysicalPnp.WiringCrossingDefectReader
import PhysicalPnp.WiringCrossingDefectFamily
import Mathlib.Tactic.LinearCombination

/-! The independently verified checker succeeds on both members of the
crossed family with arbitrary injective public numeric names. -/
namespace PhysicalPnp.WiringCrossingDefect.Reader
open Std.Sat
open SharingCircle (Order Site data copy left right)

def station (e σ : Order n) (f : Site n→V) (i : Fin n) : Station V where
  window := ⟨f (data i),f (data (e i)),f (copy (σ i))⟩
  dataRow := ⟨f (data i),f (left i),f (right i)⟩
  copyRow := ⟨f (copy i),f (left i),f (right i)⟩

theorem formula_eq (e σ : Order n) (f : Site n→V) :
    (SharingCircle.formula e σ).relabel f=mounted (List.ofFn (station e σ f)) := by
  have part (is : List (Fin n)) :
      CNF.relabel f (is.flatMap (SharingCircle.block e σ))=mounted (is.map (station e σ f)) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons,List.map_cons,mounted] at ih ⊢
      change (SharingCircle.block e σ i ++ _).map _= _ ++ _
      rw [List.map_append]
      exact congrArg₂ List.append rfl ih
  simpa only [SharingCircle.formula,List.ofFn_eq_map] using part (List.finRange n)

private theorem score_tab (s : Fin n→Station V) (x : V→ZMod 3) :
    score (List.ofFn s) x=∑i : Fin n,(weight i.val*value x (s i).window+
      correction i.val*value x (s i).dataRow-correction i.val*value x (s i).copyRow) := by
  unfold score
  rw [←Equiv.sum_comp (finCongr (List.length_ofFn (f:=s)).symm)]
  simp [List.get_ofFn]

private theorem rhs_tab (s : Fin n→Station V) : rhs (List.ofFn s)=∑i : Fin n,weight i.val := by
  unfold rhs
  rw [←Equiv.sum_comp (finCongr (List.length_ofFn (f:=s)).symm)]
  rfl

private theorem w_lane (i : Fin (m*6)) : weight i.val=charge (lane i) := rfl
private theorem h_lane (i : Fin (m*6)) :
    correction i.val= -charge (lane i)-charge (lane ((SharingCircle.rot (m*6)).symm i)) := by rw [lane_prev];rfl

open private inverse_charge total_charge from PhysicalPnp.WiringCrossingDefect in
theorem weighted_cancel (down : Order m) (mask : Fin m→Bool) (f : Site (m*6)→V) (x : V→ZMod 3) :
    score (List.ofFn (station (SharingCircle.rot (m*6)) (copyMap down mask false) f)) x=0 := by
  let e := SharingCircle.rot (m*6)
  let p := copyMap down mask false
  let w (i : Fin (m*6)) := weight i.val
  let h (i : Fin (m*6)) := correction i.val
  let a (i : Fin (m*6)) := x (f (data i))
  let c (i : Fin (m*6)) := x (f (copy i))
  have shifted (r : Order (m*6)) (g : Fin (m*6)→ZMod 3) :
      (∑i,w i*g (r i))=∑i,w (r.symm i)*g i := by
    simpa using Equiv.sum_comp r (fun i=>w (r.symm i)*g i)
  have loc (i : Fin (m*6)) : w i+w (e.symm i)+h i=0 ∧ w (p.symm i)-h i=0 := by
    have hc := inverse_charge down mask i
    dsimp [e,p,w,h]
    simp only [h_lane,w_lane]
    constructor
    · ring
    · linear_combination hc
  rw [score_tab]
  calc
    _ = ∑i, (w i*a i+w i*a (e i)+w i*c (p i)+h i*a i-h i*c i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w,h,a,c,e,p,station,value]
      ring
    _ = ∑i,((w i+w (e.symm i)+h i)*a i + (w (p.symm i)-h i)*c i) := by
      simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,shifted]
      ring
    _ = 0 := by simp only [(loc _).1,(loc _).2,zero_mul,add_zero,Finset.sum_const_zero]

open private total_charge from PhysicalPnp.WiringCrossingDefect in
theorem obstruction_no [DecidableEq V] (down : Order m) (mask : Fin m→Bool) (f : Site (m*6)→V)
    (size : ¬3∣m) : obstruction (List.ofFn (station (SharingCircle.rot (m*6)) (copyMap down mask false) f))=true := by
  simp only [obstruction,scoreArray_eq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rw [rhs_tab]
    simp only [w_lane,total_charge]
    exact fun h=>size ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  · intro v _
    apply weighted_cancel

private theorem selected_tab (s : Fin n→Station V) (x : V) : x∈selectedNames (List.ofFn s) ↔
    ∃i : Fin n,x∈(if selected (i.val : Fin 6) then [(s i).dataRow.a,(s i).copyRow.a] else [(s i).dataRow.b]) := by
  simp only [selectedNames,List.mem_flatten,List.mem_ofFn,List.get_ofFn]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨Fin.cast (List.length_ofFn (f:=s)) i,h⟩
  · rintro ⟨i,hi⟩
    let j : Fin (List.ofFn s).length := (finCongr (List.length_ofFn (f:=s)).symm) i
    exact ⟨_,⟨j,rfl⟩,hi⟩

theorem candidate_value [DecidableEq V] (e σ : Order (m*6)) (f : Site (m*6) ↪ V) (u : Site (m*6)) :
    candidate (List.ofFn (station e σ f)) (f u)=SharingCircle.lift (selected ∘ lane) u := by
  rw [Bool.eq_iff_iff]
  simp only [candidate,List.contains_iff_mem,selected_tab]
  have lane_eq (i : Fin (m*6)) : (i.val : Lane)=lane i := rfl
  simp only [lane_eq]
  rcases u with ⟨j,l⟩
  have same (i k : Fin (m*6)) (a b : Fin 4) : f (i,a)=f (k,b) ↔ i=k ∧ a=b := by
    rw [f.injective.eq_iff,Prod.ext_iff]
  fin_cases l <;> simp only [station,SharingCircle.lift,SharingCircle.data,SharingCircle.copy,
    SharingCircle.left,SharingCircle.right,Function.comp_apply]
  all_goals
    constructor
    · rintro ⟨i,hi⟩
      split at hi <;> simp_all [same]
    · intro yes
      refine ⟨j,?_⟩
      split <;> simp_all [same]

theorem check_named [DecidableEq V] (down : Order m) (mask : Fin m→Bool) (size : ¬3∣m)
    (f : Site (m*6) ↪ V) (b : Bool) :
    check ((SharingCircle.formula (SharingCircle.rot (m*6)) (copyMap down mask b)).relabel f)=some b := by
  let e := SharingCircle.rot (m*6)
  let p := copyMap down mask b
  let ss := List.ofFn (station e p f)
  change check ((SharingCircle.formula e p).relabel f)=some b
  have feq : (SharingCircle.formula e p).relabel f=mounted ss := formula_eq e p f
  have parsed : parse ((SharingCircle.formula e p).relabel f)=some ss := feq ▸ parse_mounted ss
  have holds : ((SharingCircle.formula e p).relabel f).eval (candidate ss)=true ↔
      SharingCircle.Checks e p (SharingCircle.lift (selected ∘ lane)) := by
    rw [CNF.eval_relabel,SharingCircle.eval_iff]
    exact Iff.of_eq (congrArg (SharingCircle.Checks e p) (funext (candidate_value e p f)))
  simp only [check,parsed,Option.pure_def,Bind.bind,Option.bind]
  change (if ((SharingCircle.formula e p).relabel f).eval (candidate ss) then some true
    else if obstruction ss then some false else none) = some b
  cases b with
  | false =>
    have no := obstruction_no down mask f size
    have bad := obstruction_sound _ no
    have unsat : ¬((SharingCircle.formula e p).relabel f).eval (candidate ss)=true :=
      fun valid=>bad ⟨_,feq ▸ valid⟩
    simp [unsat,ss,p,e,no]
  | true =>
    have yes := (holds.mpr (SharingCircle.checks_lift _ (positive down mask)))
    rw [yes]
    rfl

theorem read_named (down : Order m) (mask : Fin m→Bool) (size : ¬3∣m) (f : Site (m*6) ↪ ℕ)
    (b : Bool) (w : Word)
    (input : HistoryCNF.parse w=some ((SharingCircle.formula (SharingCircle.rot (m*6)) (copyMap down mask b)).relabel f)) :
    read w=some b := by
  rw [read,input]
  exact check_named down mask size f b

theorem read_file (j : ℕ) (b : Bool) : read (file j b)=some b := by
  let f : Site (cells j*6) ↪ ℕ := finProdFinEquiv.toEmbedding.trans (Fin.valEmbedding : Fin ((cells j*6)*4) ↪ ℕ)
  apply read_named (down j) (fun c=>twist c.val) (fun h=>by simpa [Nat.mod_eq_zero_of_dvd h] using count_residue j) f b
  simp only [file,program,SharingCircle.word,HistoryCNF.parse_serialize,SharingCircle.coded,CNF.relabel_relabel]
  rfl

end PhysicalPnp.WiringCrossingDefect.Reader
