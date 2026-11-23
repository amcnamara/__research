import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! A short common list of filters for each input length from a per-instance
density guarantee. Its existence is nonuniform in the input length. -/

namespace PhysicalPnp.IsolationAdvice

/-- Retain the constant and linear terms in the binomial expansion. -/
private theorem first_terms (u v k : ℕ) :
    u^(k+1)+(k+1)*v*u^k ≤ (u+v)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (u+v) (k+1)]
    calc
      _ ≤ (u^(k+1)+(k+1)*v*u^k)*(u+v) := by
        rw [pow_succ u (k+1), pow_succ u k]
        nlinarith [Nat.zero_le ((k+1)*v*v*u^k)]
      _ ≤ _ := Nat.mul_le_mul_right _ ih

/-- B independent attempts reduce the miss fraction to at most one half
when at least one B-th of the seeds work. No logarithms or real probabilities are needed. -/
theorem halve {u v B : ℕ} (positive : 0<B) (density : u+v ≤ B*v) :
    2*u^B ≤ (u+v)^B := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  have bonus := Nat.mul_le_mul_right (u^k) (show u ≤ (k+1)*v from (Nat.le_add_right u v).trans density)
  calc
    2*u^(k+1) = u^(k+1)+u*u^k := by rw [pow_succ]; ring
    _ ≤ u^(k+1)+(k+1)*v*u^k := Nat.add_le_add_left bonus _
    _ ≤ _ := first_terms u v k

/-- One list serves every member of the supplied family. The conclusion bounds
the number of seeds which need to be stored and tried per family. -/
theorem common_list {X S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (xs : Finset X) (good : X → Finset S) {B r : ℕ} (positive : 0<B)
    (many : ∀ x ∈ xs, Fintype.card S ≤ B*(good x).card)
    (small : xs.card < 2^r) :
    ∃ list : Fin (B*r) → S, ∀ x ∈ xs, ∃ i, list i ∈ good x := by
  classical
  let N := Fintype.card S
  let failures (x : X) := Fintype.piFinset (fun _ : Fin (B*r) => Finset.univ \ good x)
  let badLists := xs.biUnion failures
  have size (x : X) (hx : x ∈ xs) : 2^r * (failures x).card ≤ N^(B*r) := by
    have sum : (Finset.univ \ good x).card + (good x).card = N := by
      simpa [N] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (good x))
    have half := halve positive (sum.trans_le (many x hx))
    rw [sum] at half
    have repeated := Nat.pow_le_pow_left half r
    simpa [failures, Fintype.card_piFinset, mul_pow, pow_mul] using repeated
  have mass : 2^r * badLists.card ≤ xs.card * N^(B*r) := calc
    _ ≤ 2^r * ∑ x ∈ xs, (failures x).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ x ∈ xs, 2^r*(failures x).card := Finset.mul_sum ..
    _ ≤ ∑ _ ∈ xs, N^(B*r) := Finset.sum_le_sum size
    _ = _ := by simp
  have nonzero : 0<N^(B*r) := pow_pos Fintype.card_pos _
  have less : badLists.card < Fintype.card (Fin (B*r) → S) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    change badLists.card < N^(B*r)
    by_contra! h
    have tooMany := (Nat.mul_lt_mul_of_pos_right small nonzero).trans_le (Nat.mul_le_mul_left (2^r) h)
    omega
  have missing : ∃ list, list ∉ badLists := by
    by_contra! full
    have eq : badLists = Finset.univ := Finset.eq_univ_of_forall full
    simp [eq] at less
  obtain ⟨list,miss⟩ := missing
  refine ⟨list, fun x hx => ?_⟩
  apply Classical.byContradiction
  intro allMiss
  apply miss
  exact Finset.mem_biUnion.mpr ⟨x,hx,Fintype.mem_piFinset.mpr fun i =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun found => allMiss ⟨i,found⟩⟩⟩

/-- For n input bits, B(n+1) instances of the filter suffice simultaneously. -/
theorem per_length {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {n B : ℕ} (positive : 0<B) (xs : Finset (Fin n → Bool)) (good : (Fin n → Bool) → Finset S)
    (many : ∀ x ∈ xs, Fintype.card S ≤ B*(good x).card) :
    ∃ list : Fin (B*(n+1)) → S, ∀ x ∈ xs, ∃ i, list i ∈ good x := by
  apply common_list xs good positive many
  have card : xs.card ≤ 2^n := by simpa [Fintype.card_fun] using xs.card_le_univ
  rw [pow_succ]
  have : 0<2^n := pow_pos (by decide) n
  omega

end PhysicalPnp.IsolationAdvice
