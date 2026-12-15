import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Three algebraic steps for the public binary activation test.
The quotient and the chosen degree filtration are mathematical inputs.
-/

open Module

namespace PublicBitSubspaces

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A rectangular multiplication map suffices. The candidate bit spaces
    at this prefix together occupy at most the dimension of the prefix. -/
theorem split [FiniteDimensional K V]
    (mul inc : V →ₗ[K] W) (inject : Function.Injective inc) :
    finrank K (LinearMap.ker mul) + finrank K (LinearMap.ker (mul - inc)) ≤
      finrank K V := by
  have h : LinearMap.ker mul ⊓ LinearMap.ker (mul - inc) = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    have ha : mul x = 0 := hx.1
    have hb : mul x - inc x = 0 := hx.2
    change x = 0
    exact inject ((sub_eq_zero.mp hb).symm.trans (ha.trans (map_zero inc).symm))
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, h, finrank_bot, add_zero]
  exact Submodule.finrank_le _

/-- Kill an exterior letter. The two maps are multiplication by the symbol
    of the equation and by the letter. A cycle modulo the letter in degree
    i lifts after multiplication to an honest cycle in degree i+1.
    The recursive call uses the strict inequality a > 1. -/
theorem killLetter
    (H : ℤ → Submodule K V) (D e : V →ₗ[K] V) (a b : ℤ)
    (ha : 2 ≤ a)
    (neg : ∀ i, i < 0 → H i = ⊥)
    (step : ∀ i x, x ∈ H i → D x ∈ H (i+a))
    (letter : ∀ i x, x ∈ H i → e x ∈ H (i+1))
    (dd : ∀ x, D (D x) = 0)
    (comm : ∀ x, D (e x) = e (D x))
    (contract : ∀ i x, x ∈ H i → (e x = 0 ↔ ∃ y ∈ H (i-1), e y = x))
    (exactD : ∀ i, i < b → ∀ x ∈ H i, D x = 0 → ∃ y ∈ H (i-a), D y = x)
    (i : ℤ) (hi : i+1 < b) (x : V) (hx : x ∈ H i)
    (cycle : ∃ u ∈ H (i+a-1), e u = D x) :
    ∃ y ∈ H (i-a), ∃ z ∈ H (i-1), x = D y + e z := by
  by_cases hn : i < 0
  · rw [neg _ hn] at hx
    refine ⟨0, (H _).zero_mem, 0, (H _).zero_mem, ?_⟩
    rw [map_zero, map_zero, add_zero]
    exact hx
  have hcycle : D (e x) = 0 := by
    rw [comm]
    apply (contract (i+a) (D x) (step _ _ hx)).mpr
    exact cycle
  obtain ⟨u, hu, hdu⟩ := exactD _ hi _ (letter _ _ hx) hcycle
  have hu' : ∃ w ∈ H (i+1-a+a-1), e w = D u := by
    rw [show i+1-a+a-1 = i by omega]
    exact ⟨x,hx,hdu.symm⟩
  obtain ⟨v,hv,z,hz,huz⟩ :=
    killLetter H D e a b ha neg step letter dd comm contract exactD
      (i+1-a) (by omega) u hu hu'
  have hdz : e (D z) = e x := by
    rw [huz, map_add, dd, zero_add, comm] at hdu
    exact hdu
  rw [show i+1-a-1 = i-a by omega] at hz
  have hd : D z ∈ H i := by
    simpa only [sub_add_cancel] using step _ _ hz
  have hzero : e (x-D z) = 0 := by rw [map_sub,hdz,sub_self]
  obtain ⟨w,hw,hwx⟩ := (contract i _ ((H i).sub_mem hx hd)).mp hzero
  exact ⟨z,hz,w,hw,by rw [hwx,add_sub_cancel]⟩
termination_by (i+1).toNat
decreasing_by omega

/-- If multiplication by the leading symbol has no homology at the
    available multiplier degrees, every low-degree product can be made
    with the correspondingly low-degree multiplier. The correction uses
    idempotence of the actual Boolean polynomial. -/
theorem strictImage
    (H : ℤ → Submodule K V) (mono : Monotone H)
    (Q : V →ₗ[K] V) (a top : ℤ) (ha : 1 ≤ a)
    (idem : ∀ x ∈ H (top-a), Q (Q x) = Q x)
    (liftCycle : ∀ j ≤ top, ∀ x ∈ H j, Q x ∈ H (j+a-1) →
      ∃ b ∈ H (j-a), x - Q b ∈ H (j-1))
    (goal j : ℤ) (hj : j ≤ top) (x : V) (hx : x ∈ H j)
    (low : Q x ∈ H goal) :
    ∃ y ∈ H (goal-a), Q y = Q x := by
  by_cases done : j ≤ goal-a
  · exact ⟨x,mono done hx,rfl⟩
  obtain ⟨b,hb,hxb⟩ := liftCycle j hj x hx (mono (show goal ≤ j+a-1 by omega) low)
  have hid := idem b (mono (sub_le_sub_right hj a) hb)
  have he : Q (x - Q b + b) = Q x := by rw [map_add,map_sub,hid,sub_add_cancel]
  have hp := (H (j-1)).add_mem hxb (mono (show j-a ≤ j-1 by omega) hb)
  obtain ⟨y,hy,hyx⟩ :=
    strictImage H mono Q a top ha idem liftCycle goal (j-1) (by omega)
      _ hp (by rw [he]; exact low)
  exact ⟨y,hy,hyx.trans he⟩
termination_by (j+a-goal).toNat
decreasing_by omega

/-- At a fixed multiplier degree, U contains the cycles, V the outputs,
    and W₀ the preceding terms. A leading cycle at each occupied-block
    filtration index is a boundary there. Lift the boundary, improving
    the multiplier until it has the requested filtration index.
    At a final zero layer this also proves vanishing of homology. -/
theorem liftLayers {U W₀ : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup W₀] [Module K W₀]
    (A : ℕ → Submodule K U) (B : ℕ → Submodule K V) (down : Antitone B)
    (D : U →ₗ[K] V) (E : W₀ →ₗ[K] U) (zero : ∀ w, D (E w) = 0)
    (cycle : ∀ i u, u ∈ A i → D u ∈ B (i+1) → ∃ w, u - E w ∈ A (i+1))
    (j : ℕ) (u : U) (hu : u ∈ A 0) (hdu : D u ∈ B j) :
    ∃ w, u - E w ∈ A j := by
  induction j with
  | zero => exact ⟨0, by rw [map_zero,sub_zero]; exact hu⟩
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih (down (Nat.le_succ _) hdu)
    obtain ⟨w,hw⟩ := cycle j _ hv (by rw [map_sub,zero,sub_zero]; exact hdu)
    exact ⟨v+w,by rw [map_add,←sub_sub]; exact hw⟩

end PublicBitSubspaces

#print axioms PublicBitSubspaces.split
#print axioms PublicBitSubspaces.killLetter
#print axioms PublicBitSubspaces.strictImage

#print axioms PublicBitSubspaces.liftLayers
