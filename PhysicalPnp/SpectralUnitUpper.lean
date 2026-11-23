import PhysicalPnp.SpectralUnitUpperPolynomial
import PhysicalPnp.SpectralUnitLower

/-! Exact unnormalized traces on the original positive unit CNF. Odd
weights contribute zero. Finite-difference cancellation therefore permits
replacement by a polynomial supported only on the all-true assignment. -/

namespace PhysicalPnp.SpectralUnitUpper
open Polynomial
open SpectralUnitLower (trace alternating badCount)

private theorem count_le (n : ℕ) (a : Fin n→Bool) : badCount n a≤n := by
  simpa only [badCount,List.length_ofFn] using (List.count_le_length (a:=false) (l:=List.ofFn a))

private theorem zero_iff (n : ℕ) (a : Fin n→Bool) : badCount n a=0 ↔ a=(fun _=>true) := by
  rw [badCount,List.count_eq_zero,List.mem_ofFn]
  constructor
  · intro h
    funext i
    cases v : a i
    · exact (h ⟨i,v⟩).elim
    · rfl
  · rintro rfl ⟨i,h⟩
    contradiction

/-- A consecutive-root comparison contributes precisely at the unique
assignment with zero defects; its sign there is positive. -/
private theorem at_origin (n : ℕ) (q : ℚ[X])
    (support : ∀ k : ℕ, 0<k → k≤n → q.eval (k:ℚ)=0) : alternating n q=q.eval 0 := by
  classical
  let one : Fin n→Bool := fun _=>true
  unfold alternating
  rw [Finset.sum_eq_single one]
  · rw [(zero_iff n one).mpr rfl]; simp
  · intro a _ different
    have nonzero : badCount n a≠0 := fun eq=>different ((zero_iff n a).mp eq)
    rw [support _ (Nat.pos_of_ne_zero nonzero) (count_le n a),mul_zero]
  · intro absent; exact (absent (Finset.mem_univ _)).elim

private theorem replaces (n : ℕ) (q r : ℚ[X]) (low : (q-r).natDegree<n) :
    alternating n q=alternating n r := by
  have h := SpectralUnitLower.cancel n (q-r) low
  simpa only [alternating,eval_sub,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] using h

theorem trace_alternating (n : ℕ) : trace n (witness n) = -alternating n (scoreForm (n/2)) := by
  unfold trace alternating
  simp only [SpectralUnitLower.violations_units,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  let k := badCount n a
  change (1-(k:ℚ))*((witness n).eval (k:ℚ))^2 =
    -((-1:ℚ)^k * (scoreForm (n/2)).eval (k:ℚ))
  have iq : (scoreForm (n/2)).eval (k:ℚ) = ((k:ℚ)-1)*((witness n).eval (k:ℚ))^2 := by
    simp only [scoreForm,witness,eval_mul,eval_sub,eval_X,eval_C,eval_pow]
  rcases Nat.mod_two_eq_zero_or_one k with even|odd
  · rw [(Nat.even_iff.mpr even).neg_one_pow,one_mul,iq]; ring
  · have off := odd_zero n k (count_le n a) odd
    rw [off,mul_zero,neg_zero]
    rw [iq] at off
    linarith

theorem odd_trace (d : ℕ) :
    trace (2*d+1) (witness (2*d+1)) = ((2*d+1).factorial:ℚ) := by
  rw [trace_alternating,show (2*d+1)/2=d by omega,
    replaces _ _ _ (odd_remainder d),at_origin _ _ (consecutive_zero _),consecutive_at_origin]
  simp [pow_succ,pow_mul]

theorem even_trace (d : ℕ) :
    trace (2*d) (witness (2*d)) = (1+3*(d:ℚ))*((2*d).factorial:ℚ) := by
  rw [trace_alternating,show 2*d/2=d by omega]
  by_cases dz : d=0
  · subst d
    rw [at_origin 0 _ (by omega)]
    norm_num [scoreForm,oddFilter,factors]
  · have supp (k : ℕ) (pos : 0<k) (le : k≤2*d) : (evenReference d).eval (k:ℚ)=0 := by
      simp [evenReference,consecutive_zero _ _ pos le]
    rw [replaces _ _ _ (even_remainder d (Nat.pos_of_ne_zero dz)),at_origin _ _ supp,
      evenReference,eval_mul,consecutive_at_origin]
    simp [pow_mul]
    ring

theorem exact_trace (n : ℕ) : trace n (witness n) =
    (if n%2=0 then 1+3*((n/2:ℕ):ℚ) else 1)*(n.factorial:ℚ) := by
  rcases Nat.mod_two_eq_zero_or_one n with e|o
  · obtain ⟨d,rfl⟩ : ∃d,n=2*d := ⟨n/2,by omega⟩
    rw [even_trace,if_pos e,show 2*d/2=d by omega]
  · obtain ⟨d,rfl⟩ : ∃d,n=2*d+1 := ⟨n/2,by omega⟩
    rw [odd_trace,if_neg (by omega),one_mul]

theorem positive_trace (n : ℕ) : 0<trace n (witness n) := by
  rcases Nat.mod_two_eq_zero_or_one n with e|o
  · obtain ⟨d,rfl⟩ : ∃d,n=2*d := ⟨n/2,by omega⟩
    rw [even_trace]; positivity
  · obtain ⟨d,rfl⟩ : ∃d,n=2*d+1 := ⟨n/2,by omega⟩
    rw [odd_trace]; positivity

theorem upper (n : ℕ) : ∃ p : ℚ[X], p.natDegree=n/2 ∧ 0<trace n p :=
  ⟨witness n,witness_degree n,positive_trace n⟩

/-- Exact minimum degree on the positive-unit clause family. The degree
constrains this uniform weighted trace test of the supplied energy. -/
theorem degree_budget (n d : ℕ) :
    (∃ p : ℚ[X], p.natDegree≤d ∧ 0<trace n p) ↔ n/2≤d := by
  refine ⟨?_,fun enough=>⟨witness n,(witness_degree n).le.trans enough,positive_trace n⟩⟩
  rintro ⟨p,bound,positive⟩
  exact (SpectralUnitLower.necessary_degree n p positive).trans bound

theorem hundred : (witness 100).natDegree=50 ∧ trace 100 (witness 100)=151*(Nat.factorial 100:ℚ) := by
  constructor
  · exact witness_degree 100
  · rw [exact_trace]; norm_num

end PhysicalPnp.SpectralUnitUpper
