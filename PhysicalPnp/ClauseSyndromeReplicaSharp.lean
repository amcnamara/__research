import PhysicalPnp.ClauseSyndromeReplicaDifferences

/-! A lower bound for fixed linear recovery of a replica scalar. A product of
finite differences kills every sampled geometric sequence and survives on the
omitted one. The sample levels and rational weights are arbitrary. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.Sharp

open scoped BigOperators

private theorem reduce_congr {R : Type*} [CommRing R] (ns : List R) (f g : ℕ → R)
    (i : ℕ) (agree : ∀ j, i ≤ j → j ≤ i + ns.length → f j = g j) :
    Differences.reduce ns f i = Differences.reduce ns g i := by
  induction ns generalizing f g with
  | nil => exact agree i le_rfl (by simp)
  | cons a ns ih =>
    apply ih
    intro j lower upper
    have atJ := agree j lower (by simp; omega)
    have atNext := agree (j+1) (by omega) (by simp; omega)
    simp only [Differences.step, atJ, atNext]

private theorem annihilates {R : Type*} [CommRing R] (ns : List R) (q : R) (mem : q ∈ ns) :
    (ns.map (fun a => a-q)).prod = 0 := by
  induction ns with
  | nil => simp at mem
  | cons a ns ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · simp
    · simp [ih tail]

private theorem survives {R : Type*} [CommRing R] [IsDomain R] (ns : List R) (b : R)
    (absent : b ∉ ns) : (ns.map (fun a => a-b)).prod ≠ 0 := by
  induction ns with
  | nil => simp
  | cons a ns ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (sub_ne_zero.mpr (fun h => absent (by simp [h])))
      (ih (fun h => absent (List.mem_cons_of_mem a h)))

/-- Matching an omitted geometric sequence at arguments zero through `m`
needs at least `m+1` sample indices, even if some carry the same base. -/
theorem geometric_lower {R I : Type*} [CommRing R] [IsDomain R] (m : ℕ) (s : Finset I)
    (base : I → R) (w : I → R) (b : R) (different : ∀ i ∈ s, base i ≠ b)
    (represented : ∀ j ≤ m, b^j = ∑ i ∈ s, w i * (base i)^j) :
    m+1 ≤ s.card := by
  classical
  by_contra! short
  let ns := s.toList.map base
  have missing : b ∉ ns := by
    intro h
    obtain ⟨i, mem, hit⟩ := List.mem_map.mp h
    exact different i (Finset.mem_toList.mp mem) hit
  have left : Differences.reduce ns (fun j => b^j) 0 ≠ 0 := by
    simpa using (Differences.geometric ns 1 b 0).trans_ne (by simpa using survives ns b missing)
  have right : Differences.reduce ns (fun j => ∑ i ∈ s, w i*(base i)^j) 0 = 0 := by
    rw [Differences.sum ns s (fun i j => w i*(base i)^j)]
    apply Finset.sum_eq_zero
    intro i mem
    rw [Differences.geometric, annihilates ns (base i)
      (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr mem, rfl⟩)]
    simp
  apply left
  refine (reduce_congr ns _ _ 0 ?_).trans right
  intro j _ cap
  have len : ns.length = s.card := by simp [ns]
  exact represented j (by omega)

/-- On the eigenvalues `3^j`, any target-independent rational linear recovery
from offsets above the first copy requires at least `m+1` samples. The actual
copy counts are `offset i + 1`. -/
theorem power_lower {I : Type*} (m : ℕ) (s : Finset I) (offset : I → ℕ) (w : I → ℚ)
    (later : ∀ i ∈ s, 0 < offset i)
    (represented : ∀ j ≤ m, (3:ℚ)^j = ∑ i ∈ s, w i * ((3:ℚ)^j)^(offset i+1)) :
    m+1 ≤ s.card := by
  apply geometric_lower m s (fun i => (3:ℚ)^(offset i)) w 1
  · intro i mem
    exact ne_of_gt (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt (later i mem)))
  · intro j hj
    rw [one_pow]
    apply mul_left_cancel₀ (pow_ne_zero j (by norm_num : (3:ℚ) ≠ 0))
    rw [mul_one, Finset.mul_sum]
    conv_lhs => rw [represented j hj]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm j (offset i)]
    ring

theorem odd_lower (m : ℕ) (samples : Finset ℕ) (w : ℕ → ℚ)
    (later : ∀ q ∈ samples, 0 < q)
    (represented : ∀ j ≤ m, (3:ℚ)^j = ∑ q ∈ samples, w q * ((3:ℚ)^j)^(2*q+1)) :
    m+1 ≤ samples.card :=
  power_lower m samples (fun q => 2*q) w (fun q h => Nat.mul_pos (by decide) (later q h)) represented

end PhysicalPnp.ClauseSyndrome.Replica.Sharp
