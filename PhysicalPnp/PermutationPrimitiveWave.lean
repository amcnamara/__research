import PhysicalPnp.PermutationCycleGapCongr
import PhysicalPnp.TourSwitchSATSuccessor
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! A primitive phase of order d is present in a permutation on d labels
exactly when the permutation makes one full orbit. Keeping multiple
control sectors in a single permutation turns spectral presence into an
existential test across the sectors. -/
namespace PhysicalPnp.PermutationPrimitiveWave

open Equiv Equiv.Perm

def IsWave (p : Perm V) (z : ℂ) (f : V→ℂ) := ∀x,f (p x)=z*f x
def Present (p : Perm V) (z : ℂ) := ∃f : V→ℂ,(∃x,f x≠0) ∧ IsWave p z f

theorem wave_pow (p : Perm V) (z : ℂ) (f : V→ℂ) (wave : IsWave p z f) (x : V) (m : ℕ) :
    f ((p^m) x)=z^m*f x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',mul_apply,wave,ih,←mul_assoc,←pow_succ']

theorem cycle_of_present [Fintype V] (p : Perm V) (z : ℂ) (primitive : IsPrimitiveRoot z (Fintype.card V))
    (hit : Present p z) : p.IsCycleOn Set.univ := by
  obtain ⟨f,⟨x,live⟩,wave⟩:=hit
  let visit (i : Fin (Fintype.card V)) := (p^i.val) x
  have inj : Function.Injective visit := by
    intro i j eq
    apply Fin.ext
    apply primitive.pow_inj i.isLt j.isLt
    apply mul_right_cancel₀ live
    rw [←wave_pow p z f wave,←wave_pow p z f wave]
    exact congrArg f eq
  have onto := ((Fintype.bijective_iff_injective_and_card visit).2 ⟨inj,by simp⟩).2
  have reach (y : V) : p.SameCycle x y := by
    obtain ⟨i,rfl⟩:=onto y
    exact ⟨(i.val:ℤ),by rw [zpow_natCast]⟩
  exact ⟨p.bijective.bijOn_univ,fun u _ v _=>(reach u).symm.trans (reach v)⟩

theorem rotation_wave (n : ℕ) (z : ℂ) (closes : z^(n+1)=1) :
    IsWave (finRotate (n+1)) z (fun x=>z^x.val) := by
  intro x
  change z^((finRotate (n+1)) x).val=z*z^x.val
  by_cases last : x=Fin.last n
  · subst x
    rw [finRotate_last,Fin.val_zero,pow_zero,Fin.val_last,←pow_succ',closes]
  · rw [coe_finRotate_of_ne_last last,pow_succ']

theorem present_iff [Fintype V] (p : Perm V) (z : ℂ) (pos : 0<Fintype.card V)
    (primitive : IsPrimitiveRoot z (Fintype.card V)) : Present p z ↔ p.IsCycleOn Set.univ := by
  refine ⟨cycle_of_present p z primitive,fun connected=>?_⟩
  obtain ⟨n,count⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  have prim : z^(n+1)=1 := by simpa only [count] using primitive.pow_eq_one
  obtain ⟨e,eq⟩:=PermutationCycleGap.cycle_conjugate p (finRotate (n+1)) connected
    (TourSwitchSAT.rotation_cycle _) (by simpa using count)
  have transport (x : V) : e (p x)=finRotate _ (e x) := by
    rw [←eq]; simp
  refine ⟨fun x=>z^(e x).val,⟨e.symm 0,by simp⟩,fun x=>?_⟩
  change z^(e (p x)).val=z*z^(e x).val
  rw [transport]
  exact rotation_wave n z prim (e x)

def controlled (q : A→Perm V) : Perm (A × V) where
  toFun x := (x.1,q x.1 x.2)
  invFun x := (x.1,(q x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem controlled_present (q : A→Perm V) (z : ℂ) : Present (controlled q) z ↔ ∃a,Present (q a) z := by
  classical
  constructor
  · rintro ⟨f,⟨⟨a,x⟩,hit⟩,wave⟩
    exact ⟨a,fun y=>f (a,y),⟨x,hit⟩,fun y=>wave (a,y)⟩
  · rintro ⟨a,f,⟨x,hit⟩,wave⟩
    refine ⟨fun u=>if u.1=a then f u.2 else 0,⟨(a,x),by simpa⟩,?_⟩
    rintro ⟨b,y⟩
    by_cases eq:b=a
    · subst b; simpa [controlled] using wave y
    · simp [controlled,eq]

end PhysicalPnp.PermutationPrimitiveWave
