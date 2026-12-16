import Mathlib.Tactic

/-!
Both allowances in the frozen-clock selection. All roots and logarithms
are specified by integer comparisons. The parameter B absorbs an arbitrary
fixed constant in the implementation, the frozen start, and the reciprocal
of the desired spare fraction. a is any fixed polynomial exponent in q.
-/
namespace FrozenUnaryBudgets

variable {m E k l d j u s : ℕ}

structure Grid (m E k l d j u s : ℕ) : Prop where
  epos : 0 < E
  kpos : 0 < k
  loglo : 2^(l-1) < (m^E+2)^k+2
  loghi : (m^E+2)^k+2 ≤ 2^l
  sqlo : (d-1)^2 < l
  sqhi : l ≤ d^2
  fourthlo : (j-1)^4 < l
  fourthhi : l ≤ j^4
  threeLo : (u-1)^4 < l^3
  threeHi : l^3 ≤ u^4
  caplo : (s * 2^(3*u))^(E*k) ≤ m
  caphi : m < ((s+1) * 2^(3*u))^(E*k)

abbrev Q (d j : ℕ) := 2^(d+32*j)
abbrev R (s u : ℕ) := s * 2^u
abbrev Proposal (s l d j u a : ℕ) := (s * 2^(u/2) + l) * Q d j ^ a
abbrev Call (s u E k l : ℕ) := (R s u ^ E + 2)^k * (l+1)
abbrev weight (E k a B : ℕ) := (E*k)^2 + k + a + B + 5
abbrev threshold (E k a B : ℕ) := 2^((1024 * weight E k a B)^4)

theorem rounding (g : Grid m E k l d j u s) :
    d ≤ j^2 ∧ u ≤ j^3 ∧ (j-1)^3 ≤ u ∧ l+1 ≤ 2^(4*j) := by
  have hd : d-1 < j^2 := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_left h 2
    rw [← pow_mul] at h₁
    exact not_le_of_gt (g.sqlo.trans_le g.fourthhi) h₁
  have hu : u-1 < j^3 := by
    refine lt_of_not_ge fun h => ?_
    have h₁ := Nat.pow_le_pow_left h 4
    have h₂ := Nat.pow_le_pow_left g.fourthhi 3
    rw [← pow_mul] at h₁ h₂
    exact not_le_of_gt (g.threeLo.trans_le h₂) h₁
  have hu' := Nat.pow_le_pow_left g.fourthlo.le 3
  rw [← pow_mul] at hu'
  have h₃ : (j-1)^3 ≤ u := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [← pow_mul]
    exact hu'.trans g.threeHi
  refine ⟨by omega, by omega, h₃, ?_⟩
  rw [mul_comm 4 j, pow_mul]
  have hj : j < 2^j := Nat.lt_two_pow_self
  exact Nat.succ_le_of_lt (lt_of_le_of_lt g.fourthhi
    (by_contra fun h => not_le_of_gt hj ((Nat.pow_le_pow_iff_left
      (by decide : 4 ≠ 0)).mp (le_of_not_gt h))))

theorem separation {D : ℕ} (g : Grid m E k l d j u s) (Dpos : 0 < D)
    (large : 2^((1024 * D)^4) ≤ m) :
    2 ≤ j ∧ 128*D*j^2 ≤ u ∧ 64*D*u ≤ l-1 := by
  have jm : 1024*D ≤ j := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    apply le_trans _ g.fourthhi
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have h := Nat.pow_le_pow_left (Nat.le_add_right (m^E) 2) k
    exact large.trans ((Nat.le_self_pow (Nat.mul_pos g.epos g.kpos).ne' m).trans
      ((show m^(E*k) ≤ (m^E + 2)^k by rw [pow_mul]; exact h).trans
        ((Nat.le_add_right _ 2).trans g.loghi)))
  have jj : j ≤ 2*(j-1) := by omega
  obtain ⟨_, high, low, _⟩ := rounding g
  refine ⟨by omega, ?_, ?_⟩
  · have h : 8 * (128 * D * j^2) ≤ 8 * u := by
      calc
        _ = (1024*D) * j^2 := by ring
        _ ≤ j * j^2 := Nat.mul_le_mul_right _ jm
        _ = j^3 := by ring
        _ ≤ (2*(j-1))^3 := Nat.pow_le_pow_left jj _
        _ = 8 * (j-1)^3 := by ring
        _ ≤ 8*u := Nat.mul_le_mul_left 8 low
    omega
  · have h : 16*(64*D*u) ≤ 16*(l-1) := by
      calc
        _ = (1024*D)*u := by ring
        _ ≤ j * j^3 := Nat.mul_le_mul jm high
        _ = j^4 := by ring
        _ ≤ (2*(j-1))^4 := Nat.pow_le_pow_left jj _
        _ = 16 * (j-1)^4 := by ring
        _ ≤ 16*(l-1) := Nat.mul_le_mul_left 16 (by have := g.fourthlo; omega)
    omega

/-- Use the lower log endpoint to bound the rounded-down sampler
allowance from below. The two additive constants in the log are retained. -/
theorem allowance (g : Grid m E k l d j u s) (hm : 3 ≤ m)
    (hscale : 12 * (E*k)^2 * u ≤ l-1) : 2^u ≤ s := by
  have ep := g.epos
  have kp := g.kpos
  have cp := Nat.mul_pos ep kp
  have hE := hm.trans (Nat.le_self_pow ep.ne' m)
  have hC := hm.trans (Nat.le_self_pow cp.ne' m)
  have hq : m^E + 2 ≤ m^E * m^E := by nlinarith
  have hclock : (m^E + 2)^k ≤ m^(E*k) * m^(E*k) := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hq _
  have hp : 0 < (m^E+2)^k := Nat.pow_pos (by omega)
  have low : (2^(4*u))^(E*k) ≤ m := by
    apply (Nat.pow_le_pow_iff_left (show 3*(E*k) ≠ 0 by omega)).mp
    calc
      _ = 2^(12 * (E*k)^2 * u) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      _ ≤ 2^(l-1) := Nat.pow_le_pow_right (by decide) hscale
      _ ≤ (m^E+2)^k + 2 := g.loglo.le
      _ ≤ (m^E+2)^k * m^(E*k) := by nlinarith
      _ ≤ (m^(E*k) * m^(E*k)) * m^(E*k) := Nat.mul_le_mul_right _ hclock
      _ = m^(3*(E*k)) := by rw [mul_comm 3, pow_mul m (E*k) 3]; ring
  refine le_of_not_gt fun h => ?_
  have hmax : ((s+1) * 2^(3*u))^(E*k) ≤ m := by
    apply le_trans _ low
    apply Nat.pow_le_pow_left
    calc
      _ ≤ 2^u * 2^(3*u) := Nat.mul_le_mul_right _ h
      _ = 2^(4*u) := by rw [← pow_add]; congr 1; omega
  exact not_le_of_gt g.caphi hmax

/-- Every polynomial in the field size is absorbed even when the
indexed proof has an additional half-exponent of room. -/
theorem fitProposal {a B : ℕ} (g : Grid m E k l d j u s)
    (hj : 2 ≤ j) (hu : 128 * weight E k a B * j^2 ≤ u) (hs : 2^u ≤ s) :
    B * Proposal s l d j u a ≤ R s u := by
  obtain ⟨hd, _, _, hl⟩ := rounding g
  have jw : 1 ≤ j^2 := Nat.one_le_pow _ _ (by omega)
  have j₂ := Nat.le_self_pow (by decide : 2 ≠ 0) j
  have tu : B + 1 + u/2 + (d+32*j)*a ≤ u ∧ 4*j ≤ u := by
    have hq := Nat.mul_le_mul_right a (show d+32*j ≤ 33*j^2 by omega)
    have hb := Nat.mul_le_mul_left B jw
    unfold weight at hu
    ring_nf at hq hu hb ⊢
    omega
  have lower := (le_trans hl (Nat.pow_le_pow_right (by decide) tu.2)).trans hs
  have hl' : l ≤ s * 2^(u/2) := (Nat.le_of_succ_le lower).trans
    (Nat.le_mul_of_pos_right s (Nat.pow_pos (by decide)))
  calc
    _ ≤ 2^B * ((s * 2^(u/2) + s * 2^(u/2)) * Q d j ^ a) :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left hl' _))
    _ = s * 2^(B + 1 + u/2 + (d+32*j)*a) := by
      unfold Q
      rw [← pow_mul, pow_add 2 (B+1+u/2), pow_add 2 (B+1), pow_add 2 B]
      ring
    _ ≤ R s u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) tu.1)

theorem fitCall {B : ℕ} (g : Grid m E k l d j u s)
    (exp : B + 1 + (2*k+4*j) ≤ u) (hs : 2^u ≤ s) :
    B * (R s u + Call s u E k l) ≤ m := by
  obtain ⟨_, _, _, hl⟩ := rounding g
  have cp := Nat.mul_pos g.epos g.kpos
  have rs : 1 ≤ R s u :=
    ((Nat.one_le_pow _ _ (by decide : 0 < 2)).trans hs).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have hb : R s u ^ E + 2 ≤ 4 * R s u ^ E := by
    have := Nat.one_le_pow E _ rs
    omega
  have call : Call s u E k l ≤ R s u ^ (E*k) * 2^(2*k+4*j) := by
    calc
      _ ≤ (4 * R s u ^ E)^k * 2^(4*j) := Nat.mul_le_mul (Nat.pow_le_pow_left hb _) hl
      _ = _ := by
        rw [mul_pow, pow_mul (R s u) E k, pow_add 2 (2*k), pow_mul 2 2 k]
        ring
  have rest : R s u ≤ R s u ^ (E*k) * 2^(2*k+4*j) :=
    (Nat.le_self_pow cp.ne' _).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have exponent : B + 1 + (2*k+4*j) ≤ (2*u)*(E*k) :=
    exp.trans ((show u ≤ 2*u by omega).trans (Nat.le_mul_of_pos_right _ cp))
  calc
    _ ≤ 2^B * (R s u ^ (E*k) * 2^(2*k+4*j) + R s u ^ (E*k) * 2^(2*k+4*j)) :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.add_le_add rest call)
    _ = R s u ^ (E*k) * 2^(B + 1 + (2*k+4*j)) := by
      rw [pow_add 2 (B+1), pow_add 2 B 1]
      ring
    _ ≤ R s u ^ (E*k) * 2^((2*u)*(E*k)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) exponent)
    _ = (s * 2^(3*u))^(E*k) := by
      rw [pow_mul 2 (2*u), ← mul_pow]
      unfold R
      rw [mul_assoc, ← pow_add, show u+2*u = 3*u by omega]
    _ ≤ m := g.caplo

/-- A single threshold works simultaneously for every allowance.
Arbitrary B gives the small-o estimates, including the cost of writing
and running the complete padded shorter question. -/
theorem both {a B : ℕ} (g : Grid m E k l d j u s) (Bpos : 0 < B)
    (large : threshold E k a B ≤ m) :
    B < s ∧ s ≤ R s u ∧ B * Proposal s l d j u a ≤ R s u ∧
      B * (Proposal s l d j u a + Call s u E k l) ≤ m ∧
      B * R s u ≤ m := by
  have wp : 0 < weight E k a B := by unfold weight; omega
  obtain ⟨hj, hu, hl⟩ := separation g wp large
  have hm : 3 ≤ m := by
    have three := (Nat.le_self_pow (by decide : 4 ≠ 0) (1024 * weight E k a B)).trans
      Nat.lt_two_pow_self.le
    unfold threshold at large
    exact le_trans (by omega) (three.trans large)
  have hscale : 12*(E*k)^2*u ≤ l-1 := by
    apply le_trans _ hl
    apply Nat.mul_le_mul_right
    unfold weight
    omega
  have ex : B + 1 + (2*k+4*j) ≤ u := by
    have hju := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < j by omega))).trans hu
    have hju' := (Nat.mul_le_mul_right (j^2) (show 128 ≤ 128*weight E k a B by omega)).trans hu
    have j₂ := Nat.le_self_pow (by decide : 2 ≠ 0) j
    unfold weight at hju
    omega
  have hs := allowance g hm hscale
  have pp := fitProposal g hj hu hs
  have cc := fitCall g ex hs
  have pr := (Nat.le_mul_of_pos_left _ Bpos).trans pp
  have start := (Nat.lt_two_pow_self (n := B)).trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show B ≤ u by omega)).trans hs)
  exact ⟨start, Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)), pp,
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right pr _)).trans cc,
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans cc⟩

#print axioms both

/-- Every collection of input parameters admits the integer grid. -/
theorem locate {f : ℕ → ℕ} {x : ℕ} (zero : f 0 < x) (above : ∃ t, x ≤ f t) :
    ∃ t, 0 < t ∧ f (t-1) < x ∧ x ≤ f t := by
  let t := Nat.find above
  have right : x ≤ f t := Nat.find_spec above
  have pos : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega] at right
    omega
  have prior : t-1 < Nat.find above := by change t-1 < t; omega
  exact ⟨t, pos, lt_of_not_ge (Nat.find_min above prior), right⟩

theorem ceilRoot {x b : ℕ} (pos : 0 < x) (bp : 0 < b) :
    ∃ t, 0 < t ∧ (t-1)^b < x ∧ x ≤ t^b :=
  locate (f := fun t => t^b) (by simpa [zero_pow bp.ne'] using pos)
    ⟨x, Nat.le_self_pow bp.ne' x⟩

theorem existsGrid (m : ℕ) (ep : 0 < E) (kp : 0 < k) :
    ∃ l d j u s, Grid m E k l d j u s := by
  let v := (m^E+2)^k+2
  have hp : (2:ℕ)^0 < v := by unfold v; omega
  obtain ⟨l, lp, lo, hi⟩ := locate (f := fun t => 2^t) hp ⟨v, Nat.lt_two_pow_self.le⟩
  obtain ⟨d, _, dl, dh⟩ := ceilRoot lp (by decide : 0 < 2)
  obtain ⟨j, _, jl, jh⟩ := ceilRoot lp (by decide : 0 < 4)
  obtain ⟨u, _, ul, uh⟩ := ceilRoot (Nat.pow_pos (n := 3) lp) (by decide : 0 < 4)
  have cp := Nat.mul_pos ep kp
  let f (t : ℕ) := (t * 2^(3*u))^(E*k)
  have start : f 0 < m+1 := by simp [f, zero_pow cp.ne']
  have big : m+1 ≤ f (m+1) := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans
    (Nat.le_self_pow cp.ne' _)
  obtain ⟨t, tp, tl, th⟩ := locate start ⟨m+1, big⟩
  refine ⟨l, d, j, u, t-1, ep, kp, lo, hi, dl, dh, jl, jh, ul, uh, Nat.le_of_lt_succ tl, ?_⟩
  rw [Nat.sub_add_cancel tp]
  exact th

#print axioms existsGrid

/-- Binary length factors in either budget are covered as well. -/
theorem lengths (g : Grid m E k l d j u s) : m+2 ≤ 2^l ∧ l+1 ≤ Q d j := by
  have whole : m ≤ (m^E+2)^k :=
    ((Nat.le_self_pow g.epos.ne' m).trans (Nat.le_add_right _ 2)).trans
      (Nat.le_self_pow g.kpos.ne' _)
  exact ⟨(Nat.add_le_add_right whole 2).trans g.loghi,
    (rounding g).2.2.2.trans (Nat.pow_le_pow_right (by decide) (show 4*j ≤ d+32*j by omega))⟩

#print axioms lengths

end FrozenUnaryBudgets
