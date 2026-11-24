import PhysicalPnp.ClauseSyndromeReplicaSharp
import PhysicalPnp.ClauseSyndromeCutOrder
import Mathlib.Algebra.BigOperators.Fin

/-! One fixed board of `m` disjoint switches realizes every positive
eigenvalue used in the interpolation lower bound. The forward Walsh transform
turns an identity on all target counts into a scalar identity on every mode. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.Sharp

open ClauseWalsh (character)
open scoped symmDiff BigOperators
open private site site_eq from PhysicalPnp.ClauseSyndromeCutOrder

/-- Switches in `S` have both rail parities even. At every other switch the
left rail has odd parity and the right rail has even parity. -/
def mode (S : Finset (Fin m)) (v : Fin (m*4)) : Bool :=
  let p := finProdFinEquiv.symm v
  decide (p.1 ∉ S ∧ p.2 = 0)

theorem factor_mode (S : Finset (Fin m)) (i : Fin m) :
    factor (Cut.Order.cell i) (mode S) = if i ∈ S then 3 else 1 := by
  have atSite (j : Fin 4) : mode S (site i j) = decide (i ∉ S ∧ j = 0) := by
    simp [mode,site]
  have left : site i 0 ∉ ({site i 1} : Signal (m*4)) := by simp [site_eq]
  have right : site i 2 ∉ ({site i 3} : Signal (m*4)) := by simp [site_eq]
  simp only [factor,Cut.Order.cell,ClauseWalsh.character,
    ClauseWalsh.parity_insert _ _ left,ClauseWalsh.parity_insert _ _ right,
    ClauseWalsh.parity_singleton,atSite]
  by_cases h : i ∈ S <;> norm_num [h, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]

theorem spin_mode (S : Finset (Fin m)) :
    spin (Cut.Order.batch m) (mode S) = (3:ℤ)^S.card := by
  rw [spin,Cut.Order.batch,List.map_map,← Fin.prod_univ_def]
  change (∏ i : Fin m, factor (Cut.Order.cell i) (mode S)) = _
  simp only [factor_mode]
  rw [Fintype.prod_ite_mem S (fun _ => (3:ℤ)),Finset.prod_const]

theorem batch_modes (m j : ℕ) (cap : j ≤ m) :
    ∃ x, spin (Cut.Order.batch m) x = (3:ℤ)^j := by
  obtain ⟨S, _, size⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin m))) (n := j) (by simpa using cap)
  exact ⟨mode S, (spin_mode S).trans (by rw [size])⟩

/-- The unnormalized forward Walsh transform on syndrome targets. -/
def forward (h : Signal r → ℚ) (x : Fin r → Bool) : ℚ :=
  ∑ t : Signal r, (character t x : ℚ)*h t

private def shift (a : Signal r) : Equiv.Perm (Signal r) where
  toFun t := a ∆ t
  invFun t := a ∆ t
  left_inv t := by simp
  right_inv t := by simp

private theorem forward_shift (a : Signal r) (h : Signal r → ℚ) (x : Fin r → Bool) :
    forward (fun t => h (a ∆ t)) x = (character a x : ℚ) * forward h x := by
  unfold forward
  calc
    _ = ∑ t : Signal r, (fun v : Signal r => (character (a ∆ v) x : ℚ)*h v) (shift a t) := by
      simp [shift]
    _ = ∑ t : Signal r, (character (a ∆ t) x : ℚ)*h t :=
      Equiv.sum_comp (shift a) (fun v => (character (a ∆ v) x : ℚ)*h v)
    _ = _ := by simp [ClauseWalsh.character_symmDiff,Finset.mul_sum,mul_assoc]

/-- The signed transform of the actual counts is the product of the switch
factors, with no normalization or additional measurement required. -/
theorem forward_count (cs : List (Cell r)) (x : Fin r → Bool) :
    forward (fun t => (count cs t : ℚ)) x = (spin cs x : ℚ) := by
  induction cs with
  | nil => simp [forward,count,spin,mul_ite]
  | cons c cs ih =>
    calc
      _ = forward (fun t => (count cs t : ℚ)) x +
          forward (fun t => (count cs (c.left ∆ t) : ℚ)) x +
          forward (fun t => (count cs (c.right ∆ t) : ℚ)) x := by
        simp [forward,count,mul_add,Finset.sum_add_distrib]
      _ = _ := by
        rw [forward_shift c.left (fun t => (count cs t : ℚ)),
          forward_shift c.right (fun t => (count cs t : ℚ)),ih]
        change _ = ((factor c x * spin cs x : ℤ) : ℚ)
        simp only [factor,Int.cast_mul,Int.cast_add,Int.cast_one]
        ring

private theorem forward_linear {I : Type*} (s : Finset I) (w : I → ℚ)
    (h : I → Signal r → ℚ) (x : Fin r → Bool) :
    forward (fun t => ∑ i ∈ s, w i*h i t) x = ∑ i ∈ s, w i*forward (h i) x := by
  unfold forward
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- For this single physical board even weights tailored to the board cannot
work simultaneously at every target with fewer than `m+1` later copy counts.
Only the linear recovery rule and its copy counts must be common to the targets. -/
theorem all_targets_lower {I : Type*} (m : ℕ) (s : Finset I) (offset : I → ℕ) (w : I → ℚ)
    (later : ∀ i ∈ s, 0 < offset i)
    (recover : ∀ t : Signal (m*4), (count (Cut.Order.batch m) t : ℚ) =
      ∑ i ∈ s, w i * (count (copies (Cut.Order.batch m) (offset i+1)) t : ℚ)) :
    m+1 ≤ s.card := by
  apply power_lower m s offset w later
  intro j cap
  obtain ⟨x, hit⟩ := batch_modes m j cap
  have eq := congrArg (fun h : Signal (m*4) → ℚ => forward h x) (funext recover)
  change forward _ x = forward _ x at eq
  rw [forward_linear s w (fun i t => (count (copies (Cut.Order.batch m) (offset i+1)) t : ℚ))] at eq
  simpa only [forward_count,copies_spin,hit,Int.cast_pow,Int.cast_ofNat] using eq

/-- A short list of arbitrary later odd levels misses some target on the
disjoint-pair board. It can still agree at a specified individual target. -/
theorem missed_target (m : ℕ) (samples : Finset ℕ) (w : ℕ → ℚ)
    (later : ∀ q ∈ samples, 0 < q) (short : samples.card ≤ m) :
    ∃ t : Signal (m*4), (count (Cut.Order.batch m) t : ℚ) ≠
        ∑ q ∈ samples, w q * (count (copies (Cut.Order.batch m) (2*q+1)) t : ℚ) := by
  by_contra! every
  have bound := all_targets_lower m samples (fun q => 2*q) w
    (fun q h => Nat.mul_pos (by decide) (later q h)) every
  omega

end PhysicalPnp.ClauseSyndrome.Replica.Sharp
