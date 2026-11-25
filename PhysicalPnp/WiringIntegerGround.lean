import PhysicalPnp.WiringSingleRailStates
import Mathlib.Tactic.LinearCombination

/-! The minimum squared wire amplitude on the affine integer lattice.
All feasible vectors have the same sum. Non-Boolean integer values cost
at least two extra units of squared norm. -/
namespace PhysicalPnp.WiringIntegerGround

open SharingCircle (Order word Reduced)
open WiringNinePhase (Affine)

def energy {K : Type*} [CommRing K] (x : Fin n → K) : K := ∑ i, (x i)^2

theorem mass {K : Type*} [CommRing K] (e p : Order n) (x : Fin n → K) (ok : Affine K e p x) :
    3*(∑ i, x i)=(n:K) := by
  have h : (∑ i, (x i+x (e i)+x (p i)))=∑ _ : Fin n,(1:K) := Finset.sum_congr rfl (fun i _ => ok i)
  simp only [Finset.sum_add_distrib,Equiv.sum_comp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one] at h
  linear_combination h

def kernel (e p : Order n) (d : Fin n → ℤ) : Prop := ∀ i, d i+d (e i)+d (p i)=0

theorem translate (e p : Order n) {r : Fin n → ℤ} (known : Affine ℤ e p r) (d : Fin n → ℤ) :
    Affine ℤ e p (fun i => r i+d i) ↔ kernel e p d := by
  constructor <;> intro h i <;> have a := h i <;> have b := known i <;> dsimp only at * <;> omega

def excess (x : Fin n → ℤ) : ℤ := ∑ i, x i*(x i-1)

private theorem site_nonnegative (a : ℤ) : 0≤a*(a-1) := by
  by_cases h : a≤0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem site_gap (a : ℤ) (zero : a≠0) (one : a≠1) : 2≤a*(a-1) := by
  have bound : 0≤(a+1)*(a-2) := by
    by_cases h : a≤0
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith

theorem identity (e p : Order n) (x : Fin n → ℤ) (ok : Affine ℤ e p x) :
    3*energy x=(n:ℤ)+3*excess x := by
  have sum : excess x=energy x-∑i,x i := by simp [excess,energy,mul_sub,pow_two,Finset.sum_sub_distrib]
  rw [sum]
  linear_combination mass e p x ok

theorem lower (e p : Order n) (x : Fin n → ℤ) (ok : Affine ℤ e p x) : (n:ℤ)≤3*energy x := by
  have pos : 0≤excess x := Finset.sum_nonneg (fun i _ => site_nonnegative (x i))
  linarith [identity e p x ok]

private def bits (a : Fin n → Bool) (i : Fin n) : ℤ := (a i).toNat

theorem boolean_energy (e p : Order n) (a : Fin n → Bool) (ok : Reduced e p a) :
    Affine ℤ e p (bits a) ∧ 3*energy (bits a)=(n:ℤ) := by
  have h : Affine ℤ e p (bits a) := fun i => by
    simpa only [bits,Nat.cast_add,Nat.cast_one] using congrArg (fun k : ℕ => (k:ℤ)) (ok i)
  have zero : excess (bits a)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    cases a_i : a i <;> simp [bits,a_i]
  exact ⟨h,by simpa [zero] using identity e p (bits a) h⟩

theorem gap (e p : Order n) (no : ¬HistoryCNF.BinarySAT (word e p))
    (x : Fin n → ℤ) (ok : Affine ℤ e p x) : (n:ℤ)+6≤3*energy x := by
  have bad : ∃i, x i≠0 ∧ x i≠1 := by
    by_contra! all
    apply no
    apply (SharingCircle.word_iff ..).mpr
    let a (i : Fin n) := decide (x i=1)
    have reads (i : Fin n) : ((a i).toNat : ℤ)=x i := by
      by_cases z : x i=0
      · simp [a,z]
      · simp [a,all i z]
    refine ⟨a,fun i => ?_⟩
    have eq := ok i
    rw [←reads i,←reads (e i),←reads (p i)] at eq
    exact_mod_cast eq
  obtain ⟨i,z,o⟩ := bad
  have cost : x i*(x i-1)≤excess x :=
    Finset.single_le_sum (f:=fun j => x j*(x j-1)) (fun j _ => site_nonnegative (x j)) (Finset.mem_univ i)
  linarith [site_gap (x i) z o,identity e p x ok]

private def Attained (e p : Order n) (m : ℕ) := ∃ x : Fin n → ℤ, Affine ℤ e p x ∧ (energy x).toNat=m
private theorem exists_level (e p : Order n) {r : Fin n → ℤ} (known : Affine ℤ e p r) :
    ∃m,Attained e p m := ⟨_,r,known,rfl⟩

noncomputable def ground (e p : Order n) {r : Fin n → ℤ} (known : Affine ℤ e p r) : ℕ := by
  classical
  exact Nat.find (exists_level e p known)

theorem installed (e p : Order n) {r : Fin n → ℤ} (known : Affine ℤ e p r) :
    ∃ x : Fin n → ℤ, Affine ℤ e p x ∧ energy x=(ground e p known : ℤ) := by
  classical
  obtain ⟨x,h,eq⟩ := Nat.find_spec (exists_level e p known)
  have ge : 0≤energy x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  exact ⟨x,h,by simpa only [Int.toNat_of_nonneg ge] using congrArg (fun m : ℕ => (m:ℤ)) eq⟩

theorem minimal (e p : Order n) {r : Fin n → ℤ} (known : Affine ℤ e p r)
    (x : Fin n → ℤ) (ok : Affine ℤ e p x) : (ground e p known : ℤ)≤energy x := by
  classical
  have le : ground e p known≤(energy x).toNat := Nat.find_min' (exists_level e p known) ⟨x,ok,rfl⟩
  have ge : 0≤energy x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  simpa only [Int.toNat_of_nonneg ge] using Int.ofNat_le.mpr le

theorem ground_gap (e p : Order n) {r : Fin n → ℤ} (known : Affine ℤ e p r) :
    (HistoryCNF.BinarySAT (word e p) → 3*(ground e p known:ℤ)=n) ∧
    (¬HistoryCNF.BinarySAT (word e p) → (n:ℤ)+6≤3*(ground e p known:ℤ)) := by
  obtain ⟨x,xok,xval⟩ := installed e p known
  constructor
  · intro yes
    obtain ⟨a,aok⟩ := (SharingCircle.word_iff ..).mp yes
    obtain ⟨ok,val⟩ := boolean_energy e p a aok
    linarith [minimal e p known (bits a) ok,lower e p x xok]
  · intro no
    simpa only [←xval] using gap e p no x xok

end PhysicalPnp.WiringIntegerGround
