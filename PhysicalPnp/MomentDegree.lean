import PhysicalPnp.SparseMoments
import Mathlib.Algebra.Polynomial.Expand

/-! A compact polynomial family of parity probes that uses at most logarithmic
Boolean interaction order under a witness-sparsity promise. -/

namespace PhysicalPnp.MomentDegree

open CubicEncoding SparseMoments Polynomial

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- A coordinate predicate represented as XOR of monomials of bounded size. -/
def Represents (d t : ℕ) (f : Bits d → ZMod 2) : Prop :=
  ∃ p : Phase (Fin d), CubicEncoding.degreeLE p t ∧ ∀ x, bit (eval p x) = f x

private theorem zeroRep (d t) : Represents d t (fun _ => 0) :=
  ⟨[],by simp [CubicEncoding.degreeLE],fun _ => rfl⟩

private theorem oneRep (d t) : Represents d t (fun _ => 1) :=
  ⟨[[]],by simp [CubicEncoding.degreeLE],fun _ => rfl⟩

private theorem addRep {d t} {f g : Bits d → ZMod 2} (hf : Represents d t f) (hg : Represents d t g) :
    Represents d t fun x => f x+g x := by
  obtain ⟨p,hp,evalp⟩ := hf
  obtain ⟨q,hq,evalq⟩ := hg
  refine ⟨p++q,fun m hm => (List.mem_append.mp hm).elim (hp m) (hq m),fun x => ?_⟩
  have addBit : ∀ a b, bit (xor a b) = bit a + bit b := by decide
  rw [eval_append, addBit, evalp, evalq]

private theorem sumRep {d t} {ι : Type*} (s : Finset ι) (f : ι → Bits d → ZMod 2)
    (each : ∀ i ∈ s, Represents d t (f i)) : Represents d t fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zeroRep d t
  | @insert a s miss ih =>
    simpa only [Finset.sum_insert miss] using
      addRep (each a (by simp)) (ih (fun i hi => each i (by simp [hi])))

private theorem gate_eval {d} (p : Phase (Fin d)) (i : Fin d) (x : Bits d) :
    eval (p.map (i :: ·)) x = (x i && eval p x) := by
  induction p with
  | nil => simp
  | cons m p ih => simp [ih, Bool.and_xor_distrib_left]

private theorem gateRep {d t} {f : Bits d → ZMod 2} (hf : Represents d t f) (i : Fin d) :
    Represents d (t+1) fun x => f x*bit (x i) := by
  obtain ⟨p,deg,e⟩ := hf
  refine ⟨p.map (i :: ·),?_,fun x => ?_⟩
  · intro m hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact Nat.succ_le_succ (deg a ha)
  · have mult : ∀ a b, bit (a && b) = bit b*bit a := by decide
    rw [gate_eval, mult, e]

/-- The same interaction order works for every coefficient of the j-th moment.
A factor of two in the exponent preserves degree; an odd step appends one input bit. -/
theorem moment_order (d j : ℕ) : ∃ t, 2^t ≤ j+1 ∧
    ∀ k, Represents d t (fun x => (encode x ^ j).coeff k) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases zero : j=0
    · subst j
      refine ⟨0, by decide, fun k => ?_⟩
      by_cases atZero : k=0
      · simpa only [pow_zero, coeff_one, if_pos atZero] using oneRep d 0
      · simpa only [pow_zero, coeff_one, if_neg atZero] using zeroRep d 0
    let a := j/2
    obtain ⟨t,low,prev⟩ := ih a (Nat.div_lt_self (by omega) (by decide))
    have doubled (k) : Represents d t fun x => ((encode x ^ a)^2).coeff k := by
      simp_rw [square_coeff]
      by_cases even : 2 ∣ k
      · simpa only [if_pos even] using prev (k/2)
      · simpa only [if_neg even] using zeroRep d t
    by_cases even : j%2=0
    · have e : j=a*2 := by dsimp [a]; omega
      refine ⟨t,by dsimp [a] at low; omega,fun k => ?_⟩
      simpa only [← pow_mul, ← e] using doubled k
    · have e : j=a*2+1 := by dsimp [a]; omega
      refine ⟨t+1, by rw [pow_succ]; dsimp [a] at low; omega, fun k => ?_⟩
      have expand (x : Bits d) : (encode x ^ j).coeff k =
          ∑ uv ∈ Finset.antidiagonal k, ((encode x ^ a)^2).coeff uv.1 * (encode x).coeff uv.2 := by
        rw [e, pow_succ (encode x) (a*2), pow_mul, coeff_mul]
      simp_rw [expand]
      apply sumRep
      rintro ⟨u,v⟩ _
      by_cases small : v < d
      · simpa only [encode, ofFn_coeff_eq_val_of_lt _ small, bit] using gateRep (doubled u) ⟨v,small⟩
      · simp only [encode, ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt small), mul_zero]
        exact zeroRep d (t+1)

/-- One of the fixed moment-bank masks detects every nonempty sparse relation
and that mask is a polynomial of interaction order at most floor(log₂ r). -/
theorem sparse_low_order {d r} (s : Finset (Bits d)) (few : s.card ≤ r) (yes : s.Nonempty) :
    ∃ (j : Fin r) (k : Fin (d*r+1)) (t : ℕ) (p : Phase (Fin d)),
      2^t ≤ r ∧ CubicEncoding.degreeLE p t ∧ mask d j k = Finset.univ.filter (fun x => eval p x) ∧
      ParityQueries.reply s (mask d j k) = true := by
  obtain ⟨j,k,hit⟩ := (sparse_detect s few).mp yes
  obtain ⟨t,order,reps⟩ := moment_order d j
  obtain ⟨p,deg,e⟩ := reps k
  refine ⟨j,k,t,p,order.trans j.isLt,deg,?_,hit⟩
  ext x
  simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and, ← e x]
  cases a : eval p x <;> decide

/-- Every proposed setting, including those that return zero, has the bounded order. -/
theorem bank_order {d r} {q : Finset (Bits d)} (hq : q ∈ bank d r) :
    ∃ p : Phase (Fin d), CubicEncoding.degreeLE p r.log2 ∧ q = Finset.univ.filter (fun x => eval p x) := by
  obtain ⟨row,hr,member⟩ := List.mem_flatten.mp hq
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp member
  obtain ⟨t,lower,reps⟩ := moment_order d j
  obtain ⟨p,deg,e⟩ := reps k
  have le : t ≤ r.log2 := (Nat.le_log2 (by have := j.isLt; omega)).mpr (lower.trans j.isLt)
  refine ⟨p,fun u hu => (deg u hu).trans le,?_⟩
  ext x
  simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and, ← e x]
  cases a : eval p x <;> decide

end PhysicalPnp.MomentDegree
