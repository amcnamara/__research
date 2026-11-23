import PhysicalPnp.PinBatchSearch
import Mathlib.Algebra.Polynomial.ofFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand

/-!
Evaluate a word's binary coefficient polynomial at all elements of a prime
field. Distinct words collide at at most d−1 points. Each member of a small
family therefore has a bucket containing it alone. The test is specified as
a succinct predicate on candidate words. This is the polynomial-evaluation
construction underlying Kautz–Singleton superimposed codes, *Nonrandom
Binary Superimposed Codes*, IEEE Transactions on Information Theory 10
(1964), pp. 363–377. See also Assadi, Chakrabarty and Khanna, Lemma 4.2,
https://arxiv.org/abs/2007.06098.
-/

namespace PhysicalPnp.PinHashSearch

open Polynomial
open Transmission (Word)

/-- The arithmetic predicate used in the query does not enumerate the Boolean cube. -/
def hash {p d : ℕ} (a : ZMod p) (x : Word d) : ZMod p :=
  ∑ i : Fin d, if x i then a^i.val else 0

def polynomial (p : ℕ) (x : Word d) : Polynomial (ZMod p) :=
  ofFn d (fun i => if x i then 1 else 0)

theorem eval_polynomial (a : ZMod p) (x : Word d) : (polynomial p x).eval a = hash a x := by
  rw [polynomial, ofFn_eq_sum_monomial, Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> simp [eval_monomial, h]

theorem polynomial_injective (p : ℕ) [Fact p.Prime] (d : ℕ) :
    Function.Injective (polynomial (d := d) p) := by
  intro x y eq
  have same := injective_ofFn d eq
  funext i
  have h := congrFun same i
  cases a : x i <;> cases b : y i <;> simp [a,b] at h ⊢

theorem degree_bound (p : ℕ) (x : Word d) : (polynomial p x).natDegree ≤ d-1 := by
  cases d with
  | zero => simp [polynomial]
  | succ d => exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega : 1 ≤ d+1) _)

def collisions {p : ℕ} [NeZero p] (x y : Word d) : Finset (ZMod p) :=
  Finset.univ.filter fun a => hash a x = hash a y

theorem collision_bound {p : ℕ} [Fact p.Prime] {x y : Word d} (ne : x ≠ y) :
    (collisions (p := p) x y).card ≤ d-1 := by
  let D := polynomial p x - polynomial p y
  have nz : D ≠ 0 := sub_ne_zero.mpr (fun eq => ne (polynomial_injective p d eq))
  have sub : collisions (p := p) x y ⊆ D.roots.toFinset := by
    intro a ha
    apply Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr ?_)
    change ((polynomial p x - polynomial p y).eval a) = 0
    rw [eval_sub, eval_polynomial, eval_polynomial, sub_eq_zero]
    exact (Finset.mem_filter.mp ha).2
  have degree : D.natDegree ≤ d-1 := by
    simpa only [D, max_self] using natDegree_sub_le_of_le (degree_bound p x) (degree_bound p y)
  exact (Finset.card_le_card sub).trans (D.roots.toFinset_card_le.trans ((Polynomial.card_roots' D).trans degree))

abbrev Bucket (p : ℕ) := ZMod p × ZMod p
abbrev Test (d p : ℕ) := Bucket p × Option (Fin d × Bool)

def bitTest (key : Option (Fin d × Bool)) (x : Word d) : Bool :=
  match key with | none => true | some (i,b) => x i == b

def accepts {d p : ℕ} (t : Test d p) (x : Word d) : Bool :=
  decide (hash t.1.1 x = t.1.2) && bitTest t.2 x

def bucket (w : Finset (Word d)) (c : Bucket p) := w.filter (fun x => hash c.1 x = c.2)

def mask (t : Test d p) : Finset (Word d) := Finset.univ.filter (fun x => accepts t x)
def responses (w : Finset (Word d)) (t : Test d p) : Bool := PinBatchSearch.reply w (mask t)

theorem response_base (w : Finset (Word d)) (c : Bucket p) :
    responses w (c,none) = true ↔ (bucket w c).Nonempty := by
  simp [responses, PinBatchSearch.reply, Finset.Nonempty, mask, accepts, bitTest, bucket]

theorem response_bit (w : Finset (Word d)) (c : Bucket p) (i : Fin d) (b : Bool) :
    responses w (c,some (i,b)) = true ↔ ∃ x ∈ bucket w c, x i = b := by
  simp [responses, PinBatchSearch.reply, Finset.Nonempty, mask, accepts, bitTest, bucket, and_assoc]

theorem isolated {p : ℕ} [Fact p.Prime] (w : Finset (Word d)) {x : Word d} (hx : x ∈ w)
    (enough : (w.card-1)*(d-1) < p) : ∃ a : ZMod p, bucket w (a,hash a x) = {x} := by
  let rivals := w.erase x
  let bad := rivals.biUnion (collisions (p := p) x)
  have counted : bad.card ≤ (w.card-1)*(d-1) := calc
    bad.card ≤ ∑ y ∈ rivals, (collisions (p := p) x y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ rivals, (d-1) := Finset.sum_le_sum fun y hy => collision_bound (Finset.mem_erase.mp hy).1.symm
    _ = _ := by simp [rivals, Finset.card_erase_of_mem hx]
  have miss : ∃ a : ZMod p, a ∉ bad := by
    by_contra! full
    have eq : bad = Finset.univ := Finset.eq_univ_of_forall full
    rw [eq, Finset.card_univ, ZMod.card] at counted
    omega
  obtain ⟨a,out⟩ := miss
  refine ⟨a, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨yw,eq⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_singleton.mpr
    by_contra different
    exact out (Finset.mem_biUnion.mpr ⟨y,Finset.mem_erase.mpr ⟨different,yw⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a,eq.symm⟩⟩)
  · intro hy
    obtain rfl := Finset.mem_singleton.mp hy
    exact Finset.mem_filter.mpr ⟨hx,rfl⟩

def primePool (n : ℕ) := (Finset.Ioc n (2*n)).filter Nat.Prime
private theorem primePool_pos (n : ℕ) (hn : 0<n) : (primePool n).Nonempty := by
  obtain ⟨p,pp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
  exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lo,hi⟩,pp⟩⟩

/-- Bounded executable prime selection, including zero-width and empty-family promises. -/
def modulus (d r : ℕ) := (primePool (max 1 (d*r))).min' (primePool_pos _ (by positivity))

theorem modulus_spec (d r : ℕ) :
    (modulus d r).Prime ∧ d*r < modulus d r ∧ modulus d r ≤ 2*(d*r+1) := by
  have mem : modulus d r ∈ primePool (max 1 (d*r)) := Finset.min'_mem _ _
  obtain ⟨inside,prime⟩ := Finset.mem_filter.mp mem
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp inside
  exact ⟨prime, by omega, by omega⟩

instance modulusPrime (d r : ℕ) : Fact (modulus d r).Prime := ⟨(modulus_spec d r).1⟩

theorem bank_size (d p : ℕ) [NeZero p] : Fintype.card (Test d p) = p^2*(2*d+1) := by
  simp only [Test, Bucket, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool, ZMod.card]
  ring

theorem polynomial_budget (d r : ℕ) :
    Fintype.card (Test d (modulus d r)) ≤ (2*(d*r+1))^2 * (2*d+1) := by
  rw [bank_size]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (modulus_spec d r).2.2 _)

end PhysicalPnp.PinHashSearch
