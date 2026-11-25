import PhysicalPnp.SplitCubicTraceTorsion

/-! A nonzero leading coefficient preserves the split-cubic divisibility
obstruction. The nonsingular Legendre family contains a trace-zero member
at exactly the primes congruent to three modulo four. -/
namespace PhysicalPnp.SplitCubicTrace

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The invertible affine substitution is `(x,y) ↦ (d*x,d*y)`. The point
at infinity is included in both counts. -/
theorem scale_count (a b c : K) {d : K} (hd : d≠0) :
    points (fun x => d*cubic a b c x) = points (cubic (d*a) (d*b) (d*c)) := by
  let e := Equiv.mulLeft₀ d hd
  let f := cubic (d*a) (d*b) (d*c)
  have scale (x : K) : f (d*x) = d^2*(d*cubic a b c x) := by unfold f cubic; ring
  have fibers (x : K) :
      {y : K // y^2=d*cubic a b c x} ≃ {y : K // y^2=f (e x)} := by
    apply Equiv.subtypeEquiv e
    intro y
    change y^2=d*cubic a b c x ↔ (d*y)^2=f (d*x)
    rw [mul_pow,scale]
    exact ⟨congrArg (fun u => d^2*u),mul_left_cancel₀ (pow_ne_zero 2 hd)⟩
  unfold points
  congr 1
  calc
    _ = ∑ x : K,(Finset.univ.filter (fun y : K => y^2=f (e x))).card := by
      apply Finset.sum_congr rfl
      intro x _
      simpa only [Fintype.card_subtype] using Fintype.card_congr (fibers x)
    _ = _ := Equiv.sum_comp e (fun x => (Finset.univ.filter (fun y : K => y^2=f x)).card)

theorem four_dvd_split {a b c d : K} (odd : ringChar K≠2)
    (hd : d≠0) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    4 ∣ points (fun x => d*cubic a b c x) := by
  rw [scale_count _ _ _ hd]
  apply four_dvd_points odd
  · exact fun h => ab (mul_left_cancel₀ hd h)
  · exact fun h => ac (mul_left_cancel₀ hd h)
  · exact fun h => bc (mul_left_cancel₀ hd h)

theorem split_prime_residue (p : ℕ) [Fact p.Prime] (one : p%4=1) {a b c d : ZMod p}
    (hd : d≠0) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    trace (fun x => d*cubic a b c x)%4=2 := by
  have odd : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨k,h⟩ := four_dvd_split odd hd ab ac bc
  rw [trace,ZMod.card,h]
  omega

omit [Fintype K] [DecidableEq K] in
/-- Pairwise polynomial differences give the exact factorization of a
short Weierstrass polynomial from three distinct roots. -/
theorem short_factor {A B a b c : K} (ha : a^3+A*a+B=0) (hb : b^3+A*b+B=0)
    (hc : c^3+A*c+B=0) (ab : a≠b) (ac : a≠c) (bc : b≠c) (x : K) :
    x^3+A*x+B = cubic a b c x := by
  have pair {u v : K} (uv : u≠v) (hu : u^3+A*u+B=0) (hv : v^3+A*v+B=0) :
      u^2+u*v+v^2+A=0 := by
    apply (mul_eq_zero.mp (show (u-v)*(u^2+u*v+v^2+A)=0 by linear_combination hu-hv)).resolve_left
      (sub_ne_zero.mpr uv)
  have qab := pair ab ha hb
  have qbc := pair bc hb hc
  have sum0 : a+b+c=0 := (mul_eq_zero.mp (show (a-c)*(a+b+c)=0 by linear_combination qab-qbc)).resolve_left
    (sub_ne_zero.mpr ac)
  rw [show c= -(a+b) by linear_combination sum0]
  unfold cubic
  linear_combination ha+(x-a)*qab

theorem short_prime_residue (p : ℕ) [Fact p.Prime] (one : p%4=1) {A B a b c : ZMod p}
    (ha : a^3+A*a+B=0) (hb : b^3+A*b+B=0) (hc : c^3+A*c+B=0)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : trace (fun x => x^3+A*x+B)%4=2 := by
  rw [funext (short_factor ha hb hc ab ac bc)]
  exact prime_residue p one ab ac bc

omit [Fintype K] [DecidableEq K] in
theorem legendre_smooth_iff (odd : ringChar K≠2) (parameter : K) :
    (curve 0 1 parameter).Δ≠0 ↔ parameter≠0 ∧ parameter≠1 := by
  constructor
  · intro h
    constructor <;> rintro rfl <;> simp [discriminant] at h
  · rintro ⟨hz,ho⟩
    exact smooth odd zero_ne_one hz.symm ho.symm

theorem exists_trace_zero (p : ℕ) [Fact p.Prime] :
    (∃ parameter : ZMod p,(curve 0 1 parameter).Δ≠0 ∧ trace (legendre parameter)=0) ↔ p%4=3 := by
  constructor
  · rintro ⟨u,good,vanishes⟩
    by_cases two : p=2
    · subst p
      have h : (2:ZMod 2)=0 := CharP.cast_eq_zero (ZMod 2) 2
      simp [discriminant,h] at good
    have odd : ringChar (ZMod p)≠2 := by rwa [ZMod.ringChar_zmod_n]
    obtain ⟨hz,ho⟩ := (legendre_smooth_iff odd u).mp good
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two two)) with one|three
    · exact (legendre_ne_zero p one hz ho vanishes).elim
    · exact three
  · intro three
    have odd : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
    refine ⟨-1,(legendre_smooth_iff odd _).mpr ⟨neg_ne_zero.mpr one_ne_zero,?_⟩,legendre_minus_one p three⟩
    exact Ring.neg_one_ne_one_of_char_ne_two odd

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem samples_nonsingular : (curve (0:ZMod 7) 1 (-1)).Δ≠0 ∧ (curve (0:ZMod 7) 1 3).Δ≠0 := by
  rw [discriminant,discriminant]
  decide

end PhysicalPnp.SplitCubicTrace
