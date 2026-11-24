import PhysicalPnp.ClauseSyndromeReplicaRecovery
import Mathlib.Tactic.Linarith

/-! Bounds on every intermediate integer of the replica reconstruction. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.Recovery

open Differences

theorem window_member (f : ℕ→α) (n i : ℕ) (v : α) :
    v ∈ window f n i ↔ ∃ j, i ≤ j ∧ j < i + n ∧ f j = v := by
  induction n generalizing i with
  | zero=>simp [window]; omega
  | succ n ih=>
    rw [window,List.mem_cons,ih]
    constructor
    · rintro (e|⟨j,lo,hi,e⟩)
      · exact ⟨i,le_rfl,by omega,e.symm⟩
      · exact ⟨j,by omega,by omega,e⟩
    · rintro ⟨j,lo,hi,e⟩
      by_cases same : j=i
      · exact Or.inl (same ▸ e.symm)
      · exact Or.inr ⟨j,by omega,by omega,e⟩

theorem level_iff (m k : ℕ) : k∈levels m ↔ ∃j,j≤m ∧ k=2*j+3 := by
  rw [levels,window_member]
  constructor
  · rintro ⟨j,_,hi,eq⟩; exact ⟨j,by omega,eq.symm⟩
  · rintro ⟨j,hi,rfl⟩; exact ⟨j,Nat.zero_le _,by omega,rfl⟩

def Fits (b : ℤ) (xs : List ℤ) := ∀z∈xs,-b≤z ∧ z≤b

def stages : List ℤ→List ℤ→List (List ℤ)
  | [],xs=>[xs]
  | a::as,xs=>xs::stages as (narrow a xs)

private theorem narrower (a A B : ℤ) (lo : 0≤a) (hi : a≤A) (pos : 0≤B)
    (xs : List ℤ) (bound : Fits B xs) : Fits ((A+1)*B) (narrow a xs) := by
  induction xs with
  | nil=>simp [Fits,narrow]
  | cons u us ih=>
    cases us with
    | nil=>simp [Fits,narrow]
    | cons v vs=>
      have hu:=bound u (by simp)
      have hv:=bound v (by simp)
      have hab:=mul_le_mul_of_nonneg_right hi pos
      intro z hz
      rcases List.mem_cons.mp hz with rfl|later
      · obtain ⟨hu₁,hu₂⟩:=hu
        obtain ⟨hv₁,hv₂⟩:=hv
        constructor <;> nlinarith [mul_le_mul_of_nonneg_left hu₁ lo,mul_le_mul_of_nonneg_left hu₂ lo]
      · exact ih (fun w h=>bound w (List.mem_cons_of_mem _ h)) z later

private theorem stage_bound (ns : List ℤ) (A B : ℤ) (pos : 0≤A) (bp : 0≤B)
    (weights : ∀a∈ns,0≤a ∧ a≤A) (xs : List ℤ) (bound : Fits B xs) :
    ∀ys∈stages ns xs,Fits ((A+1)^ns.length*B) ys := by
  induction ns generalizing xs B with
  | nil=>simpa [stages,Fits] using bound
  | cons a as ih=>
    have h:=weights a (by simp)
    intro ys hy
    rcases List.mem_cons.mp hy with rfl|later
    · have growth : B≤(A+1)^(a::as).length*B := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1≤A+1 by omega)) bp
      intro z hz
      obtain ⟨low,high⟩:=bound z hz
      constructor <;> omega
    · have next:=ih ((A+1)*B) (by positivity) (fun w hw=>weights w (List.mem_cons_of_mem _ hw))
          _ (narrower a A B h.1 h.2 bp xs bound) ys later
      convert next using 1
      simp only [List.length_cons,pow_succ]; ring

def exponent (m : ℕ) := 2*((2*m+3)*m)+(4*m+1)*(m+1)

/-- Every intermediate signed magnitude is at most two to a quadratic in
the number of original switches. This includes all the physical readings. -/
theorem precision (cs : List (Cell r)) (t : Signal r) :
    ∀ys∈stages (nodes cs.length) (row cs.length (fun k=>(count (copies cs k) t:ℤ))),
      Fits ((2:ℤ)^(exponent cs.length)) ys := by
  let m:=cs.length
  let A:ℤ:=9^m
  let B:ℤ:=3^((2*m+3)*m)
  have apos : 0≤A := by dsimp [A]; positivity
  have bpos : 0≤B := by dsimp [B]; positivity
  have weights (a : ℤ) (ha : a∈nodes m) : 0≤a ∧ a≤A := by
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp ha
    have h:=List.mem_range.mp hj
    exact ⟨by positivity,pow_le_pow_right₀ (by decide : (1:ℤ)≤9) (by omega : j≤m)⟩
  have first : Fits B (row m (fun k=>(count (copies cs k) t:ℤ))) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|later
    · constructor <;> omega
    · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp later
      obtain ⟨j,jm,rfl⟩:=(level_iff m k).mp hk
      have len : (copies cs (2*j+3)).length≤(2*m+3)*m := by
        rw [copies_length]; exact Nat.mul_le_mul_right _ (by omega)
      have lim:=(count_bound (copies cs (2*j+3)) t).trans (Nat.pow_le_pow_right (by decide : 0<3) len)
      exact ⟨by omega,by dsimp only [B]; exact_mod_cast lim⟩
  have apow : A+1≤(2:ℤ)^(4*m+1) := by
    have h : (9:ℤ)^m≤(2^4)^m := pow_le_pow_left₀ (by decide) (by decide) m
    have one : (1:ℤ)≤(2^4)^m := one_le_pow₀ (by decide)
    calc A+1≤(2^4:ℤ)^m+(2^4)^m := add_le_add h one
         _=2^(4*m+1) := by rw [pow_succ (2:ℤ) (4*m),pow_mul (2:ℤ) 4 m]; ring
  have bpow : B≤(2:ℤ)^(2*((2*m+3)*m)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by decide) (by decide) _
  have cap : (A+1)^(nodes m).length*B≤(2:ℤ)^(exponent m) := by
    rw [nodes_length]
    calc _≤((2:ℤ)^(4*m+1))^(m+1)*2^(2*((2*m+3)*m)) :=
           mul_le_mul (pow_le_pow_left₀ (by omega) apow _) bpow bpos (by positivity)
         _=2^(exponent m) := by rw [←pow_mul,←pow_add,exponent,Nat.add_comm]
  intro ys hy z hz
  obtain ⟨low,high⟩:=stage_bound (nodes m) A B apos bpos weights _ first ys hy z hz
  exact ⟨(neg_le_neg cap).trans low,high.trans cap⟩

end PhysicalPnp.ClauseSyndrome.Replica.Recovery
