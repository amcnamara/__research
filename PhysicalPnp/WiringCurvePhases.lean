import PhysicalPnp.WiringCurveFactors

/-! A regular arc covering all but the last three window origins leaves
only three candidate phases. Global conservation recovers the last bit,
even for an arbitrary permutation of the remaining copy ports. -/
namespace PhysicalPnp.WiringCurve

open SharingCircle
open private rotate_mod from PhysicalPnp.SharingCircle

def phase (p : Fin 3) (i : Fin n) := decide (i.val%3=p.val)

def Arc (σ : Order (m+3)) : Prop := ∀i : Fin m,σ (Fin.castAdd 3 i)=straight (m+3) (Fin.castAdd 3 i)

theorem phase_straight (n : ℕ) (divides : 3∣n) (p : Fin 3) :
    Reduced (rot n) (straight n) (phase p) := by
  intro i
  have r₁:=rotate_mod divides i
  have r₂:=rotate_mod divides (rot n i)
  have pn:=p.isLt
  change (phase p i).toNat+(phase p (rot n i)).toNat+(phase p (rot n (rot n i))).toNat=1
  unfold phase
  have num (k : ℕ) : (decide (k%3=p.val)).toNat=if k%3=p.val then 1 else 0:=by split_ifs <;> simp_all
  simp only [num]
  split_ifs <;> omega

private def atPos (x : Data (m+3)) (t : ℕ) := if h:t<m+3 then (x ⟨t,h⟩).toNat else 0

private theorem window {σ : Order (m+3)} (arc : Arc σ) (a : Core (rot _) σ) (t : ℕ) (ht : t<m) :
    atPos a.val t+atPos a.val (t+1)+atPos a.val (t+2)=1 := by
  let i : Fin m:=⟨t,ht⟩
  have eq:=a.property (Fin.castAdd 3 i)
  have one : rot (m+3) (Fin.castAdd 3 i)=⟨t+1,by omega⟩:=finRotate_of_lt (by dsimp [i];omega)
  have two : rot (m+3) ⟨t+1,by omega⟩=⟨t+2,by omega⟩:=finRotate_of_lt (by omega)
  rw [arc i] at eq
  change (a.val (Fin.castAdd 3 i)).toNat+(a.val (rot _ (Fin.castAdd 3 i))).toNat+
    (a.val (rot _ (rot _ (Fin.castAdd 3 i)))).toNat=1 at eq
  rw [one,two] at eq
  simpa [atPos,show t<m+3 by omega,show t+1<m+3 by omega,show t+2<m+3 by omega,i] using eq

private theorem repeats {σ : Order (m+3)} (arc : Arc σ) (a : Core (rot _) σ) (t : ℕ) (ht : t≤m+1) :
    atPos a.val t=atPos a.val (t%3) := by
  induction t using Nat.strong_induction_on with
  | h t ih=>
    by_cases short:t<3
    · rw [Nat.mod_eq_of_lt short]
    have h₁:=window arc a (t-3) (by omega)
    have h₂:=window arc a (t-3+1) (by omega)
    have old:=ih (t-3) (by omega) (by omega)
    rw [show t-3+1+1=t-3+2 by omega,show t-3+1+2=t by omega] at h₂
    rw [show (t-3)%3=t%3 by omega] at old
    omega

private theorem onehot : ∀(x : Fin 3→Bool), (x 0).toNat+(x 1).toNat+(x 2).toNat=1 →
    ∃p : Fin 3,∀j,x j=decide (j=p) := by decide +kernel

private theorem determined (x y : Data n) (last_ : Fin n)
    (before : ∀i,i≠last_→x i=y i) (count : ∑i,(x i).toNat=∑i,(y i).toNat) : x=y := by
  have agree : ∑i∈Finset.univ.erase last_,(x i).toNat=∑i∈Finset.univ.erase last_,(y i).toNat :=
    Finset.sum_congr rfl (fun i hi=>congrArg Bool.toNat (before i (Finset.mem_erase.mp hi).1))
  have xs:=Finset.sum_erase_add (f:=fun i=>(x i).toNat) Finset.univ (Finset.mem_univ last_)
  have ys:=Finset.sum_erase_add (f:=fun i=>(y i).toNat) Finset.univ (Finset.mem_univ last_)
  dsimp only at xs ys
  funext i
  by_cases eq:i=last_
  · subst i;have same : (x last_).toNat=(y last_).toNat:=by omega
    cases hx:x last_ <;> cases hy:y last_ <;> simp_all
  · exact before i eq

theorem phases_exhaustive (r : ℕ) {σ : Order (3*r+3)} (arc : Arc σ) (a : Core (rot _) σ) :
    ∃p : Fin 3,a.val=phase p := by
  let first_ (j : Fin 3) : Fin (3*r+3):=⟨j.val,by omega⟩
  let x (j : Fin 3):=a.val (first_ j)
  have ones : (x 0).toNat+(x 1).toNat+(x 2).toNat=1 := by
    cases r with
    | zero=>
      have h:=conservation _ _ _ a.property
      change 3*(∑i : Fin 3,(a.val i).toNat)=3 at h
      rw [Fin.sum_univ_three] at h
      change (a.val 0).toNat+(a.val 1).toNat+(a.val 2).toNat=1
      omega
    | succ r=>
      have h:=window arc a 0 (by omega)
      simpa [x,first_,atPos] using h
  obtain ⟨p,hp⟩:=onehot x ones
  refine ⟨p,determined a.val (phase p) ⟨3*r+2,by omega⟩ ?_ ?_⟩
  · intro i ne
    have bound : i.val≤3*r+1:=by
      have nd : i.val≠3*r+2:=fun eq=>ne (Fin.ext eq)
      omega
    let j : Fin 3:=⟨i.val%3,Nat.mod_lt _ (by decide)⟩
    have periodic_:=repeats arc a i.val bound
    have small : i.val%3<3*r+3:=by omega
    have local_ : (a.val i).toNat=(x j).toNat:=by simpa [atPos,x,first_,j,i.isLt,small] using periodic_
    have indicator : x j=phase p i:=by simpa [phase,j,Fin.ext_iff] using hp j
    rw [indicator] at local_
    cases h1:a.val i <;> cases h2:phase p i <;> simp_all
  · have sameTarget:=conservation _ _ _ (phase_straight (3*r+3) (by omega) p)
    have actual:=conservation _ _ _ a.property
    omega

theorem phase_injective (r : ℕ) : Function.Injective (fun p : Fin 3=>phase (n:=3*r+3) p) := by
  intro p q eq
  have atP:=congrFun eq (⟨p.val,by omega⟩ : Fin (3*r+3))
  apply Fin.ext;simpa [phase,Nat.mod_eq_of_lt p.isLt] using atP

end PhysicalPnp.WiringCurve
