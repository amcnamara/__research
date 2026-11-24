import PhysicalPnp.PermutationPrimitiveFilter
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Reconstruct the population at each exact period from the traces of
ordinary permutation powers. The executable triangular solve receives
integer counts, not individual access to the controlled labels. -/
namespace PhysicalPnp.PermutationReturnCounts

open Equiv Equiv.Perm

def returns [Fintype V] [DecidableEq V] (p : Perm V) (t : ℕ) :=
  (Finset.univ.filter (fun x=>(p^t) x=x)).card

noncomputable def population [Fintype V] (p : Perm V) (m : ℕ) :=
  (Finset.univ.filter (fun x=>Function.minimalPeriod p x=m)).card

theorem trace_returns [Fintype V] [DecidableEq V] (p : Perm V) (t : ℕ) :
    Matrix.trace ((p^t).permMatrix ℕ)=returns p t := by
  have sets : Function.fixedPoints (p^t) = (↑(Finset.univ.filter (fun x=>(p^t) x=x)) : Set V) := by
    ext x; simp [Function.fixedPoints,Function.IsFixedPt]
  rw [Matrix.trace_permutation,sets,Set.ncard_coe_Finset]; rfl

theorem returns_iff (p : Perm V) (x : V) (t : ℕ) :
    (p^t) x=x ↔ Function.minimalPeriod p x∣t := by
  rw [Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

theorem divisor_sum [Fintype V] [DecidableEq V] (p : Perm V) (t : ℕ) (pos : 0<t) :
    returns p t=∑i∈Finset.range (t+1),if i∣t then population p i else 0 := by
  classical
  have spread (i : ℕ) : (if i∣t then population p i else 0)=
      ∑x : V,if Function.minimalPeriod p x=i then (if i∣t then 1 else 0) else 0 := by
    by_cases d:i∣t
    · simp only [if_pos d,population,Finset.card_filter]
    · simp only [if_neg d,ite_self,Finset.sum_const_zero]
  simp_rw [spread]
  rw [Finset.sum_comm,returns,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  let m:=Function.minimalPeriod p x
  simp only [returns_iff]
  change (if m∣t then 1 else 0)=∑i∈Finset.range (t+1),if m=i then (if i∣t then 1 else 0) else 0
  simp only [Finset.sum_ite_eq,Finset.mem_range]
  by_cases dvd:m∣t
  · rw [if_pos dvd,if_pos (Nat.lt_succ_of_le (Nat.le_of_dvd pos dvd))]
  · simp [dvd]

theorem recurrence [Fintype V] [DecidableEq V] (p : Perm V) (k : ℕ) :
    returns p (k+1) =
      (∑i : Fin (k+1), if i.val∣k+1 then population p i.val else 0)+population p (k+1) := by
  rw [divisor_sum p _ (Nat.succ_pos _),Finset.sum_range_succ,Fin.sum_univ_eq_sum_range (fun i=>if i∣k+1 then population p i else 0)]
  simp

/-- A table for periods 0,…,k. Row zero is reserved. -/
def bins (R : ℕ→ℕ) : (k : ℕ) → Vector ℕ (k+1)
  | 0=>Vector.replicate 1 0
  | k+1=>
    let prev:=bins R k
    let used:=∑i : Fin (k+1), if i.val∣k+1 then prev.get i else 0
    Vector.ofFn (Fin.snoc prev.get (R (k+1)-used))

private theorem readRow (f : Fin m→ℕ) (i : Fin m) : (Vector.ofFn f).get i=f i := by simp [Vector.get]

theorem bins_spec [Fintype V] [DecidableEq V] (p : Perm V) (k : ℕ)
    (R : ℕ→ℕ) (input : ∀t,0<t→t≤k→R t=returns p t) (i : Fin (k+1)) :
    (bins R k).get i=population p i.val := by
  induction k with
  | zero=>
    have zero (x : V) : Function.minimalPeriod p x≠0 :=
      (Function.minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts x)).ne'
    have hi : i.val=0 := by omega
    simp [bins,Vector.get,population,hi,zero]
  | succ k ih=>
    have previous (j : Fin (k+1)) := ih (fun t pos h=>input t pos (by omega)) j
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [bins,readRow,Fin.snoc_last,Fin.val_last]
      rw [input _ (Nat.succ_pos _) le_rfl,recurrence]
      simp_rw [previous]
      omega
    · simpa only [bins,readRow,Fin.snoc_castSucc] using previous j

theorem full_period [Fintype V] (p : Perm V) (x : V) :
    Function.minimalPeriod p x=Fintype.card V ↔ p.IsCycleOn Set.univ := by
  constructor
  · intro eq
    let visit (i : Fin (Fintype.card V)):=(p^i.val) x
    have injective : Function.Injective visit := by
      intro i j same
      apply Fin.ext
      apply Function.iterate_injOn_Iio_minimalPeriod (f:=p) (x:=x) (eq.symm ▸ i.isLt) (eq.symm ▸ j.isLt)
      simpa only [visit,Perm.coe_pow] using same
    have onto:=((Fintype.bijective_iff_injective_and_card visit).2 ⟨injective,by simp⟩).2
    have reach (y : V) : p.SameCycle x y := by
      obtain ⟨i,rfl⟩:=onto y
      exact ⟨(i.val:ℤ),by rw [zpow_natCast]⟩
    exact ⟨p.bijective.bijOn_univ,fun u _ v _=>(reach u).symm.trans (reach v)⟩
  · intro cycle
    have fin : p.IsCycleOn (Finset.univ : Finset V) := by simpa using cycle
    apply Nat.le_antisymm Function.minimalPeriod_le_card
    apply Nat.le_of_dvd (Function.minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts x))
    have closed : (p^Function.minimalPeriod p x) x=x := (returns_iff ..).2 dvd_rfl
    simpa only [Finset.card_univ] using (fin.pow_apply_eq (Finset.mem_univ x)).1 closed

theorem controlled_period (q : A→Perm V) (a : A) (x : V) :
    Function.minimalPeriod (PermutationPrimitiveWave.controlled q) (a,x)=Function.minimalPeriod (q a) x := by
  let p:=PermutationPrimitiveWave.controlled q
  have step (t : ℕ) : (p^t) (a,x)=(a,((q a)^t) x) := by
    induction t with
    | zero=>simp
    | succ t ih=>rw [pow_succ',mul_apply,ih,pow_succ']; rfl
  have divides (t : ℕ) : Function.minimalPeriod p (a,x)∣t ↔ Function.minimalPeriod (q a) x∣t := by
    rw [←returns_iff,←returns_iff,step]
    simp
  exact Nat.dvd_antisymm ((divides _).2 dvd_rfl) ((divides _).1 dvd_rfl)

end PhysicalPnp.PermutationReturnCounts
