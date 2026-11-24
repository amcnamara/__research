import PhysicalPnp.QuantumCoolingCapacity
import PhysicalPnp.QuantumCoolingPermutationSwap

/-! The constructive rearrangement attains the upper bound of the closed
quantum protocol. Its transition amplitudes are those of a permutation
matrix on the entire system and the reservoir. -/
namespace PhysicalPnp.QuantumCoolingPermutation
open QuantumCoolingCapacity (Joint outcome success)

variable {X S R : Type*} [Fintype X] [DecidableEq X]
  [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

private def indicator (p : Equiv.Perm X) : Matrix X X ℂ :=
  fun y x=>if x=p.symm y then 1 else 0

/-- The unitary takes the joint basis ket at x to the ket at p(x). -/
noncomputable def asUnitary (p : Equiv.Perm X) : Matrix.unitaryGroup X ℂ := by
  refine ⟨indicator p,Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (p.symm i)]
  · simp [indicator,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.one_apply]
  · intro k _ diff
    simp [indicator,diff]
  · simp

theorem unitary_entry (p : Equiv.Perm X) (y x : X) :
    asUnitary p y x=if p x=y then 1 else 0 := by
  change (if x=p.symm y then (1:ℂ) else 0)=_
  simp only [p.apply_eq_iff_eq_symm_apply]

omit [Fintype S] in
private theorem one_output (r : S×R) (G : Finset S) :
    (∑s∈G,∑a : R,if r=(s,a) then (1:ℝ) else 0)=(if r.1∈G then 1 else 0) := by
  obtain ⟨s,r⟩ := r
  simp [Prod.mk.injEq,ite_and]

theorem born_success (p : Equiv.Perm (S×R)) (seed : R) (G : Finset S) :
    success (asUnitary p) seed G=(hitCount p seed G:ℝ)/Fintype.card S := by
  have atPair (s : S) (r : R) (x : S) :
      Complex.normSq (asUnitary p (s,r) (x,seed))=(if p (x,seed)=(s,r) then (1:ℝ) else 0) := by
    rw [unitary_entry]; split <;> simp
  simp only [success,outcome,atPair,←Finset.sum_div]
  apply congrArg (·/(Fintype.card S:ℝ))
  calc
    _ = ∑s∈G,∑x : S,∑r : R,if p (x,seed)=(s,r) then (1:ℝ) else 0 :=
      Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _ = ∑x : S,∑s∈G,∑r : R,if p (x,seed)=(s,r) then (1:ℝ) else 0 := Finset.sum_comm
    _ = ∑x : S,if (p (x,seed)).1∈G then (1:ℝ) else 0 := Finset.sum_congr rfl (fun x _=>one_output (p (x,seed)) G)
    _ = _ := by simp [hitCount]

theorem exact_fraction (G : Finset (Fin D)) (seed : Fin A) :
    success (asUnitary (arrange G seed)) seed G=(min D (G.card*A):ℕ)/(D:ℝ) := by
  simp [born_success,hit_count]

theorem saturates (G : Finset (Fin D)) (seed : Fin A) :
    success (asUnitary (arrange G seed)) seed G=min 1 ((A:ℝ)*G.card/D) := by
  rw [exact_fraction]
  by_cases empty : D=0
  · simp [empty]
  · have pos : (0:ℝ)<D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
    by_cases enough : D≤G.card*A
    · have realBound : (D:ℝ)≤(A:ℝ)*G.card := by exact_mod_cast (Nat.mul_comm G.card A ▸ enough)
      rw [min_eq_left enough,min_eq_left ((one_le_div pos).mpr realBound),div_self pos.ne']
    · have less : G.card*A≤D := by omega
      have realBound : (A:ℝ)*G.card≤D := by exact_mod_cast (Nat.mul_comm G.card A ▸ less)
      rw [min_eq_right less,min_eq_right ((div_le_one pos).mpr realBound),Nat.cast_mul,mul_comm]

theorem optimal (U : Joint (Fin D) (Fin A)) (seed : Fin A) (G : Finset (Fin D)) :
    success U seed G≤success (asUnitary (arrange G seed)) seed G := by
  rw [saturates]
  simpa using QuantumCoolingCapacity.cap U seed G

theorem known_certain (target : Bits n) :
    success (asUnitary (knownWord target)) (fun _=>false) {target}=1 := by
  rw [born_success]
  have hits : hitCount (knownWord target) (fun _=>false) {target}=Fintype.card (Bits n) := by
    have every (x : Bits n) : ((knownWord target) (x,fun _=>false)).1=target := by
      funext i; exact Bool.false_xor _
    simp [hitCount,every]
  rw [hits,div_self]
  exact_mod_cast Fintype.card_ne_zero

end PhysicalPnp.QuantumCoolingPermutation
