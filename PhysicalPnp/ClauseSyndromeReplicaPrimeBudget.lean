import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! A polynomial-size detector alphabet for prime residues. The product
needed for an m-switch ternary count exceeds the entire single-copy range. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.PrimeBudget

open scoped BigOperators

def bound (m : ℕ) := 32*(m+1)^2

def primes (m : ℕ) : Finset ℕ :=
  (Finset.range (bound m+1)).filter fun p=>p.Prime ∧ 2<p

@[simp] theorem mem_primes (m p : ℕ) : p∈primes m ↔ p.Prime ∧ 2<p ∧ p≤bound m := by
  simp only [primes,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  tauto

private def upTo (b : ℕ) := (Finset.range (b+1)).filter Nat.Prime

private theorem estimate (n : ℕ) (hn : 0<n) : n.centralBinom ≤ (2*n)^(upTo (2*n)).card := by
  let wt (p : ℕ) := p^n.centralBinom.factorization p
  have filtered : ∏ p∈upTo (2*n),wt p = ∏ p∈Finset.range (2*n+1),wt p := by
    apply Finset.prod_filter_of_ne
    intro p _ h
    by_contra composite
    exact h (by simp [wt,Nat.factorization_eq_zero_of_non_prime _ composite])
  calc
    _ = ∏p∈upTo (2*n),wt p := (filtered.trans (Nat.prod_pow_factorization_centralBinom n)).symm
    _ ≤ ∏_p∈upTo (2*n),2*n := Finset.prod_le_prod' fun _ _=>Nat.pow_factorization_choose_le (by omega)
    _ = _ := Finset.prod_const _

private theorem base_cap (k : ℕ) (pos : 0<k) : 32*k^2 ≤ 2^(7*k) := by
  have small : k≤2^k := (show k<2^k from Nat.lt_two_pow_self).le
  calc
    _ ≤ 32*(2^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
    _ = 2^(5+2*k) := by rw [pow_add,show 2*k=k*2 by omega,pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- At least m+1 usable odd primes occur in the explicit measurement budget. -/
theorem card_lower (m : ℕ) : m+1≤(primes m).card := by
  let k:=m+1
  let n:=16*k^2
  have hk : 0<k := Nat.succ_pos _
  have nlarge : 4≤n := by
    have positive := pow_pos hk 2
    dsimp [n]
    omega
  have top : 2*n=bound m := by dsimp [n,k,bound]; ring
  have present : 2∈upTo (2*n) := by simp [upTo,Nat.prime_two]; omega
  have reduced : (upTo (2*n)).erase 2=primes m := by
    ext p
    rw [mem_primes,Finset.mem_erase]
    simp only [upTo,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,top]
    constructor
    · rintro ⟨ne,limit,prime⟩
      exact ⟨prime,lt_of_le_of_ne prime.two_le (Ne.symm ne),limit⟩
    · rintro ⟨prime,odd,limit⟩
      exact ⟨by omega,limit,prime⟩
  have actual := Finset.card_erase_add_one present
  rw [reduced] at actual
  change k≤_
  suffices k<(upTo (2*n)).card by omega
  by_contra few
  have count_le : (upTo (2*n)).card≤k := Nat.le_of_not_gt few
  have big := Nat.four_pow_lt_mul_centralBinom n nlarge
  have weak := estimate n (by omega)
  have pos : 0<2*n := by omega
  have cheap : n*n.centralBinom ≤ (2:ℕ)^(2*n) := by
    calc
      _ ≤ (2*n)*(2*n)^(upTo (2*n)).card := Nat.mul_le_mul (by omega) weak
      _ = (2*n)^((upTo (2*n)).card+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ (2*n)^(k+1) := Nat.pow_le_pow_right pos (Nat.succ_le_succ count_le)
      _ ≤ (2^(7*k))^(k+1) := Nat.pow_le_pow_left (by rw [top]; exact base_cap k hk) _
      _ = 2^((7*k)*(k+1)) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        have sq : k≤k^2 := by simpa [pow_two] using Nat.mul_le_mul_left k (show 1≤k from hk)
        dsimp [n]; nlinarith only [sq,Nat.zero_le (k^2)])
  have same : (2:ℕ)^(2*n)=4^n := by rw [pow_mul]; norm_num
  omega

theorem prime_product (m : ℕ) : 3^m < ∏p∈primes m,p := by
  calc
    3^m < 3^(m+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    _ ≤ 3^(primes m).card := Nat.pow_le_pow_right (by decide) (card_lower _)
    _ = ∏_p∈primes m,3 := (Finset.prod_const _).symm
    _ ≤ _ := Finset.prod_le_prod' fun p hp=>(mem_primes m p).mp hp |>.2.1

/-- The first m+1 odd primes in the public finite range suffice. -/
def selected (m : ℕ) : Finset ℕ := (((primes m).sort (·≤·)).take (m+1)).toFinset

theorem selected_subset (m : ℕ) : selected m ⊆ primes m := by
  intro p hp
  have mem := List.mem_of_mem_take (List.mem_toFinset.mp hp)
  simpa using mem

theorem selected_card (m : ℕ) : (selected m).card=m+1 := by
  have nd : (((primes m).sort (·≤·)).take (m+1)).Nodup := ((primes m).sort_nodup (·≤·)).take
  rw [selected,List.toFinset_card_of_nodup nd,List.length_take,Finset.length_sort,min_eq_left (card_lower m)]

theorem selected_product (m : ℕ) : 3^m < ∏p∈selected m,p := by
  calc
    3^m < 3^(m+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    _ = ∏_p∈selected m,3 := by rw [Finset.prod_const,selected_card]
    _ ≤ _ := Finset.prod_le_prod' fun p hp=>(mem_primes m p).mp (selected_subset m hp) |>.2.1

theorem total_replicas (m : ℕ) : ∑p∈selected m,p ≤ (m+1)*bound m := by
  calc
    ∑p∈selected m,p ≤ ∑_p∈selected m,bound m :=
      Finset.sum_le_sum fun p hp=>(mem_primes m p).mp (selected_subset m hp) |>.2.2
    _ = _ := by simp [selected_card]

end PhysicalPnp.ClauseSyndrome.Replica.PrimeBudget
