import PhysicalPnp.WiringCrossedCount

/-! Counted local transfers for the two original twelve-station controls
and three different proper permutations used to grow matched rings. -/
namespace PhysicalPnp.WiringCrossed.Controls

open SharingCircle
open WiringCurve (Full)

def positive : Order 12 where
  toFun := ![4, 10, 1, 5, 3, 2, 8, 6, 0, 11, 9, 7]
  invFun := ![8, 2, 5, 4, 0, 3, 7, 11, 6, 10, 1, 9]
  left_inv := by decide
  right_inv := by decide

def negative : Order 12 where
  toFun := ![5, 4, 1, 10, 3, 2, 8, 6, 0, 11, 9, 7]
  invFun := ![8, 2, 5, 4, 1, 0, 7, 11, 6, 10, 3, 9]
  left_inv := by decide
  right_inv := by decide

def alternative : Order 12 where
  toFun := ![4, 3, 1, 5, 10, 2, 8, 6, 0, 11, 9, 7]
  invFun := ![8, 2, 5, 1, 0, 3, 7, 11, 6, 10, 4, 9]
  left_inv := by decide
  right_inv := by decide

def falseOnly : Order 12 where
  toFun := ![8, 4, 1, 5, 3, 2, 10, 6, 0, 11, 9, 7]
  invFun := ![8, 2, 5, 4, 1, 3, 7, 11, 0, 10, 6, 9]
  left_inv := by decide
  right_inv := by decide

def trueOnly : Order 12 where
  toFun := ![4, 10, 1, 5, 3, 2, 9, 6, 0, 11, 8, 7]
  invFun := ![8, 2, 5, 4, 0, 3, 7, 11, 10, 6, 1, 9]
  left_inv := by decide
  right_inv := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem transfers :
    (count positive false,count positive true)=(4,1) ∧
    (count negative false,count negative true)=(0,0) ∧
    (count alternative false,count alternative true)=(4,1) ∧
    (count falseOnly false,count falseOnly true)=(1,0) ∧
    (count trueOnly false,count trueOnly true)=(0,1) := by decide +kernel

def paired (s : Fin k→Bool) : Program k := fun j=>if s j then alternative else positive

theorem paired_counts (s : Fin k→Bool) (j : Fin k) :
    count (paired s j) false=4 ∧ count (paired s j) true=1 := by
  have a:=transfers.1
  have b:=transfers.2.2.1
  cases h:s j
  · simpa only [paired,h,Bool.false_eq_true,if_false] using Prod.ext_iff.mp a
  · simpa only [paired,h,if_true] using Prod.ext_iff.mp b

theorem paired_models (s : Fin k→Bool) (hk : 0<k) :
    Fintype.card (Full (rot _) (wires (paired s)))=(4^k+1)*2^(8*k) := by
  rw [model_count _ hk]
  simp [fun i=>(paired_counts s i).1,fun i=>(paired_counts s i).2]

/-- The original count loses the verdict modulo five at every odd length. -/
theorem paired_blind (r : ℕ) (s : Fin (2*r+1)→Bool) :
    5 ∣ Fintype.card (Full (rot _) (wires (paired s))) := by
  rw [paired_models _ (by omega)]
  apply dvd_mul_of_dvd_left
  have h : 5 ∣ 4^(2*r+1)+1 := by
    rw [←ZMod.natCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [pow_succ,pow_mul]
    rw [show (4:ZMod 5)^2=1 by decide,one_pow,one_mul]
    decide
  exact h

theorem paired_curve (s : Fin k→Bool) : WiringCurve.Five.trace (coefficient (paired s))≠0 := by
  apply (curve_iff _).mpr
  apply (channel_iff _).mpr
  exact ⟨true,fun j=>by rw [(paired_counts s j).2];decide⟩

/-- Place individually viable, incompatible boundary conditions at
opposite ends of the given list of unconstrained crossed superblocks. -/
def forced (s : Fin k→Bool) (b : Bool) : Program (k+2) :=
  Fin.cons falseOnly (Fin.snoc (paired s) (if b then falseOnly else trueOnly))

private theorem forced_zero (s : Fin k→Bool) (b : Bool) : forced s b 0=falseOnly := rfl
private theorem forced_last (s : Fin k→Bool) (b : Bool) :
    forced s b (Fin.last k).succ=(if b then falseOnly else trueOnly) := by
  simp only [forced,Fin.cons_succ,Fin.snoc_last]
private theorem forced_middle (s : Fin k→Bool) (b : Bool) (i : Fin k) :
    forced s b i.castSucc.succ=paired s i := by
  simp only [forced,Fin.cons_succ,Fin.snoc_castSucc]

set_option maxRecDepth 32768 in
private theorem false_counts : count falseOnly false=1 ∧ count falseOnly true=0 :=
  ⟨congrArg (fun z : ℕ×ℕ=>z.1) transfers.2.2.2.1,congrArg (fun z : ℕ×ℕ=>z.2) transfers.2.2.2.1⟩
set_option maxRecDepth 32768 in
private theorem true_counts : count trueOnly false=0 ∧ count trueOnly true=1 :=
  ⟨congrArg (fun z : ℕ×ℕ=>z.1) transfers.2.2.2.2,congrArg (fun z : ℕ×ℕ=>z.2) transfers.2.2.2.2⟩

theorem local_viable (s : Fin k→Bool) (b : Bool) (j : Fin (k+2)) :
    ∃ q : Bool,0<count (forced s b j) q := by
  refine Fin.cases ?_ (fun i=>?_) j
  · exact ⟨false,by rw [forced_zero,false_counts.1];decide⟩
  · refine Fin.lastCases ?_ (fun h=>?_) i
    · rw [forced_last]
      cases b
      · exact ⟨true,by rw [if_neg (by decide),true_counts.2];decide⟩
      · exact ⟨false,by rw [if_pos rfl,false_counts.1];decide⟩
    · exact ⟨true,by rw [forced_middle,(paired_counts s h).2];decide⟩

theorem forced_outcome (s : Fin k→Bool) (b : Bool) :
    HistoryCNF.BinarySAT (file (forced s b)) ↔ b=true := by
  rw [channel_iff]
  constructor
  · rintro ⟨q,ok⟩
    cases b
    · have front:=ok 0
      have back:=ok (Fin.last k).succ
      cases q
      · rw [forced_last,if_neg (by decide),true_counts.1] at back
        exact False.elim (Nat.lt_irrefl _ back)
      · rw [forced_zero,false_counts.2] at front
        exact False.elim (Nat.lt_irrefl _ front)
    · rfl
  · rintro rfl
    refine ⟨false,Fin.cases (by rw [forced_zero,false_counts.1];decide) (fun i=>?_)⟩
    refine Fin.lastCases (by rw [forced_last,if_pos rfl,false_counts.1];decide) (fun h=>?_) i
    rw [forced_middle,(paired_counts s h).1]
    decide

end PhysicalPnp.WiringCrossed.Controls
