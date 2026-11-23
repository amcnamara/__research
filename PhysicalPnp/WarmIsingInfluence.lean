import PhysicalPnp.GibbsHeatCoins

/-!
Influence of one signed Ising bond on the binary heat-bath law. The
fugacity parametrization gives `(1-z)/(1+z)`. For the usual coupling
parametrization see T. Hayes, *A simple condition implying rapid mixing of
single-site dynamics on spin systems*, https://doi.org/10.1109/FOCS.2006.6.
-/

namespace PhysicalPnp.WarmIsingInfluence

variable {V J : Type*} [DecidableEq V]

abbrev Free (pins : Finset V) := {v : V // v ∉ pins}

def extend (pins : Finset V) (fixed : V → Bool) (x : Free pins → Bool) (v : V) : Bool :=
  if h : v ∈ pins then fixed v else x ⟨v,h⟩

@[simp] theorem extend_free (pins : Finset V) (fixed : V → Bool) (x : Free pins → Bool) (i : Free pins) :
    extend pins fixed x i.val = x i := by simp [extend,i.property]

@[simp] theorem extend_pinned (pins : Finset V) (fixed : V → Bool) (x : Free pins → Bool) {i : V} (hi : i ∈ pins) :
    extend pins fixed x i = fixed i := by simp [extend,hi]

theorem extend_update (pins : Finset V) (fixed : V → Bool) (x : Free pins → Bool) (i : Free pins) (b : Bool) :
    extend pins fixed (Function.update x i b) = Function.update (extend pins fixed x) i.val b := by
  funext j
  by_cases eq : j = i.val
  · subst j
    simp
  · rw [Function.update_of_ne eq]
    by_cases h : j ∈ pins
    · simp [extend,h]
    · have diff : (⟨j,h⟩ : Free pins) ≠ i := fun same => eq (congrArg Subtype.val same)
      simp [extend,h,Function.update_of_ne diff]

def pinnedEnergy [Fintype J] (G : SignedCut.Network V J) (pins : Finset V) (fixed : V → Bool)
    (x : Free pins → Bool) := SignedCut.energy G (extend pins fixed x)

theorem pinned_coin [Fintype J] (G : SignedCut.Network V J) (pins : Finset V) (fixed : V → Bool)
    {z : ℝ} (hz : 0 < z) (i : Free pins) (x : Free pins → Bool) (b : Bool) :
    (GibbsHeatCoins.coins (pinnedEnergy G pins fixed) hz).prob i x b =
      (GibbsHeatCoins.coins (SignedCut.energy G) hz).prob i.val (extend pins fixed x) b := by
  simp only [GibbsHeatCoins.coins,pinnedEnergy,extend_update]

structure Simple (G : SignedCut.Network V J) : Prop where
  loopless : ∀ e, G.left e ≠ G.right e
  unique_pair : ∀ a b, (G.left a = G.left b ∧ G.right a = G.right b) ∨
    (G.left a = G.right b ∧ G.right a = G.left b) → a = b

/-- Conditional probability of writing true after adding a bond whose other
endpoint favors `favor`. `A,B` are the positive weights of the other terms. -/
noncomputable def tilt (z A B : ℝ) (favor : Bool) :=
  if favor then B/(z*A+B) else z*B/(A+z*B)

noncomputable def influence (z : ℝ) := (1-z)/(1+z)

theorem tilt_bound {z A B : ℝ} (hz : 0 < z) (cold : z ≤ 1) (ha : 0 < A) (hb : 0 < B) :
    |tilt z A B true - tilt z A B false| ≤ influence z := by
  have ab : 0 < (z*A+B)*(A+z*B) := by positivity
  have exact : tilt z A B true - tilt z A B false = A*B*((1-z)*(1+z))/((z*A+B)*(A+z*B)) := by
    simp only [tilt,if_true,if_false]
    field_simp
    ring
  have pos : 0 ≤ A*B*((1-z)*(1+z))/((z*A+B)*(A+z*B)) :=
    div_nonneg (mul_nonneg (mul_pos ha hb).le (mul_nonneg (sub_nonneg.mpr cold) (by positivity))) ab.le
  rw [exact,abs_of_nonneg pos,influence,div_le_div_iff₀ ab (by positivity)]
  have remainder := mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr cold)) (sq_nonneg (A-B))
  nlinarith only [remainder]

theorem tilt_any {z A B : ℝ} (hz : 0 < z) (cold : z ≤ 1) (ha : 0 < A) (hb : 0 < B) (a b : Bool) :
    |tilt z A B a - tilt z A B b| ≤ influence z := by
  have bound := tilt_bound hz cold ha hb
  have nonneg := (abs_nonneg _).trans bound
  cases a <;> cases b
  · simpa using nonneg
  · simpa only [abs_sub_comm] using bound
  · exact bound
  · simpa using nonneg

theorem three_quarters : influence (3/4) = 1/7 := by norm_num [influence]

end PhysicalPnp.WarmIsingInfluence
