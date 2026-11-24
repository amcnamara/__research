import PhysicalPnp.PairGroundIdentifiability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Perfectly randomized two-spin readings bound the number of messages
that can have disjoint classical encodings. The per-atom estimate is the
balanced pairwise-independent min-entropy bound of Gavinsky and Pudlák,
https://arxiv.org/abs/1503.08154. Here we also charge exact decoding. -/

namespace PhysicalPnp.PairHiddenCapacity

open PairGroundIdentifiability (Bits Law Mean Term SamePairs uniform uniform_pairs)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def sign (a b : Bool) : K := if a=b then 1 else -1

private def value (target x : Bits V) : Option V→K
  | none => 1
  | some i => sign (target i) (x i)

def score (target x : Bits V) : K := ∑i : Option V,value target x i

private theorem unary (μ : Law V K) (flat : SamePairs μ (uniform V K)) (z : Bits V) (i : V) :
    (∑x,μ.mass x*sign (z i) (x i))=0 := by
  let t : Term V K := Term.unary i (sign (z i))
  change Mean μ t.eval=0
  rw [PairGroundIdentifiability.mean_term]
  have rates (a b : Bool) := (flat i i a b).trans (uniform_pairs (K:=K) i i a b)
  simp only [t,Term.unary,Fintype.sum_bool,rates]
  cases z i <;> norm_num [sign]

private theorem binary (μ : Law V K) (flat : SamePairs μ (uniform V K)) (z : Bits V) (i j : V) :
    (∑x,μ.mass x*(sign (z i) (x i)*sign (z j) (x j)))=if i=j then 1 else 0 := by
  let t : Term V K := ⟨i,j,fun a b=>sign (z i) a*sign (z j) b⟩
  change Mean μ t.eval=_
  rw [PairGroundIdentifiability.mean_term]
  have rates (a b : Bool) := (flat i j a b).trans (uniform_pairs (K:=K) i j a b)
  simp only [t,Fintype.sum_bool,rates]
  by_cases h : i=j
  · subst j; cases z i <;> norm_num [sign]
  · cases z i <;> cases z j <;> norm_num [sign,h]

private theorem orthogonal (μ : Law V K) (flat : SamePairs μ (uniform V K)) (z : Bits V) (i j : Option V) :
    (∑x,μ.mass x*(value z x i*value z x j))=if i=j then 1 else 0 := by
  cases i <;> cases j
  · simpa [value] using μ.total
  · simpa [value] using unary μ flat z _
  · simpa [value] using unary μ flat z _
  · simpa [value] using binary μ flat z _ _

theorem second_moment (μ : Law V K) (flat : SamePairs μ (uniform V K)) (z : Bits V) :
    (∑x,μ.mass x*(score z x)^2)=(Fintype.card V:K)+1 := by
  let term (x : Bits V) (i j : Option V) := μ.mass x*(value z x i*value z x j)
  have expand (x : Bits V) : (score (K:=K) z x)^2=∑i,∑j,value z x i*value z x j := by
    unfold score
    rw [sq,Finset.sum_mul_sum]
  calc
    _=∑x,∑i,∑j,term x i j := by simp only [expand,Finset.mul_sum,term]
    _=∑i,∑x,∑j,term x i j := Finset.sum_comm
    _=∑i,∑j,∑x,term x i j := Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _=_ := by simp [term,orthogonal μ flat,Fintype.card_option]

theorem atom (μ : Law V K) (flat : SamePairs μ (uniform V K)) (z : Bits V) :
    μ.mass z*((Fintype.card V:K)+1)≤1 := by
  have diagonal : score (K:=K) z z=(Fintype.card V:K)+1 := by
    simp [score,Fintype.sum_option,value,sign,add_comm]
  have bound := Finset.single_le_sum (f:=fun x=>μ.mass x*(score z x)^2)
    (fun x _=>mul_nonneg (μ.nonneg x) (sq_nonneg _)) (Finset.mem_univ z)
  change μ.mass z*(score z z)^2≤_ at bound
  rw [second_moment μ flat z,diagonal,sq,←mul_assoc] at bound
  apply (mul_le_mul_right (show (0:K)<Fintype.card V+1 by positivity)).mp
  simpa only [one_mul] using bound

/-- Arbitrary correlated real or rational preparations, with one public
decoder correct on every state that has positive weight. -/
theorem records (n : ℕ) (prepare : Bits (Fin n)→Law V K)
    (flat : ∀m,SamePairs (prepare m) (uniform V K)) (read : Bits V→Bits (Fin n))
    (correct : ∀m x,0<(prepare m).mass x → read x=m)
    (S : Finset (Bits V)) (allowed : ∀m x,0<(prepare m).mass x → x∈S) :
    2^n*(Fintype.card V+1)≤S.card := by
  let width : K := Fintype.card V+1
  have one (x : Bits V) : (∑m,(prepare m).mass x*width)≤1 := by
    rw [Finset.sum_eq_single (read x)]
    · exact atom _ (flat _) x
    · intro m _ other
      have zero : (prepare m).mass x=0 := le_antisymm
        (le_of_not_gt fun pos=>other (correct m x pos).symm) ((prepare m).nonneg x)
      rw [zero,zero_mul]
    · simp
  have bound : ((2:K)^n)*width≤(S.card:K) := calc
    _=∑ m : Bits (Fin n),∑x,(prepare m).mass x*width := by
      simp [←Finset.sum_mul,(prepare _).total,Fintype.card_fun,nsmul_eq_mul]
    _=∑ x,∑m,(prepare m).mass x*width := Finset.sum_comm
    _≤∑ x,if x∈S then (1:K) else 0 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases present : x∈S
      · simpa [present] using one x
      · have zero (m) : (prepare m).mass x=0 := le_antisymm
          (le_of_not_gt fun pos=>present (allowed m x pos)) ((prepare m).nonneg x)
        simp [zero,present]
    _=_ := by simp
  dsimp [width] at bound
  exact_mod_cast bound

theorem packing (n : ℕ) (prepare : Bits (Fin n)→Law V K)
    (flat : ∀m,SamePairs (prepare m) (uniform V K)) (read : Bits V→Bits (Fin n))
    (correct : ∀m x,0<(prepare m).mass x → read x=m) :
    2^n*(Fintype.card V+1)≤2^Fintype.card V := by
  simpa [Fintype.card_fun] using records n prepare flat read correct Finset.univ (fun _ x _=>Finset.mem_univ x)

theorem hundred_lower (N : ℕ) (bound : 2^100*(N+1)≤2^N) : 107≤N := by
  by_contra! short
  have ceiling : 2^N≤2^106 := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases h : 100≤N
  · have enough := Nat.mul_le_mul_left (2^100) (show 101≤N+1 by omega)
    have arithmetic : 2^106<2^100*101 := by decide
    omega
  · have small : 2^N≤2^99 := Nat.pow_le_pow_right (by decide) (by omega)
    have enough := Nat.mul_le_mul_left (2^100) (Nat.succ_pos N)
    omega

end PhysicalPnp.PairHiddenCapacity
