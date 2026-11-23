import PhysicalPnp.SignedCut
import Mathlib.Tactic

/-! Overwriting a small Boolean block gives a conditional lower bound on the
Gibbs weight of any prescribed pattern, for every configuration of its exterior. -/

namespace PhysicalPnp.GibbsPatterns

noncomputable section

variable {V I J K : Type*}

abbrev Spins (V : Type*) := V → Bool

structure Pattern (V : Type*) where
  sites : Finset V
  value : V → Bool

namespace Pattern

def occurs (P : Pattern V) (x : Spins V) := ∀ v ∈ P.sites, x v = P.value v

def overwrite [DecidableEq V] (P : Pattern V) (x : Spins V) (v : V) := if v∈P.sites then P.value v else x v

theorem occurs_overwrite [DecidableEq V] (P : Pattern V) (x : Spins V) : P.occurs (P.overwrite x) :=
  fun _ hv => if_pos hv

theorem other_unchanged [DecidableEq V] (P Q : Pattern V) (apart : Disjoint P.sites Q.sites) (x : Spins V) :
    Q.occurs (P.overwrite x) ↔ Q.occurs x := by
  have eq (v) (h : v∈Q.sites) : P.overwrite x v=x v := if_neg (fun o => Finset.disjoint_left.mp apart o h)
  exact ⟨fun yes v hv => (eq v hv).symm.trans (yes v hv),fun yes v hv => (eq v hv).trans (yes v hv)⟩

/-- Retaining the erased bits makes the overwrite map injective. -/
def record [DecidableEq V] (P : Pattern V) : Spins V ↪ Spins V × (P.sites → Bool) where
  toFun x := (P.overwrite x,fun v => x v)
  inj' := by
    intro x y same
    funext v
    by_cases inside : v∈P.sites
    · exact congrFun (congrArg Prod.snd same) ⟨v,inside⟩
    · have h : P.overwrite x v=P.overwrite y v := congrFun (congrArg Prod.fst same) v
      simpa only [overwrite,if_neg inside] using h

end Pattern

section Weights

variable [Fintype V] [DecidableEq V] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def mass (E : Spins V → ℕ) (z : K) (event : Spins V → Prop) : K := by
  classical exact ∑ x, if event x then z^(E x) else 0

def probability (E : Spins V → ℕ) (z : K) (event : Spins V → Prop) :=
  mass E z event / mass E z (fun _ => True)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem split (E : Spins V → ℕ) (z : K) (old event : Spins V → Prop) :
    mass E z old = mass E z (fun x => old x ∧ event x) + mass E z (fun x => old x ∧ ¬event x) := by
  classical
  rw [mass,mass,mass,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases a : old x <;> by_cases b : event x <;> simp [a,b]

theorem mass_nonneg (E : Spins V → ℕ) {z : K} (hz : 0≤z) (event : Spins V → Prop) :
    0≤mass E z event := Finset.sum_nonneg (fun x _ => by split <;> first | exact pow_nonneg hz _ | exact le_rfl)

theorem total_pos (E : Spins V → ℕ) {z : K} (hz : 0<z) : 0<mass E z (fun _ => True) := by
  classical
  simp only [mass,if_true]
  exact Finset.sum_pos (fun _ _ => pow_pos hz _) Finset.univ_nonempty

theorem mass_mono (E : Spins V → ℕ) {z : K} (hz : 0≤z) {small large : Spins V → Prop}
    (included : ∀ x, small x → large x) : mass E z small ≤ mass E z large := by
  classical
  apply Finset.sum_le_sum
  intro x _
  by_cases hs : small x
  · simp [hs,included x hs]
  · by_cases hl : large x <;> simp [hs,hl,pow_nonneg hz]

/-- With any previously imposed event preserved by the overwrite, each lost string of
block bits is charged at most once to its new configuration. Exterior correlations are arbitrary. -/
theorem force_mass (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : Pattern V) (B : ℕ) (cost : ∀ x, E (P.overwrite x) ≤ E x+B) (old : Spins V → Prop)
    (preserve : ∀ x, old x → old (P.overwrite x)) :
    z^B * mass E z old ≤ (2:K)^P.sites.card * mass E z (fun x => old x ∧ P.occurs x) := by
  classical
  let w (t : Spins V × (P.sites → Bool)) : K := if old t.1 ∧ P.occurs t.1 then z^(E t.1) else 0
  have pos (t) : 0≤w t := by dsimp only [w]; split <;> first | exact pow_nonneg positive.le _ | exact le_rfl
  have term (x : Spins V) : z^B*(if old x then z^(E x) else 0) ≤ w (P.record x) := by
    by_cases keep : old x
    · change _ ≤ if old (P.overwrite x) ∧ P.occurs (P.overwrite x) then z^(E (P.overwrite x)) else 0
      rw [if_pos keep,if_pos ⟨preserve x keep,P.occurs_overwrite x⟩,mul_comm,← pow_add]
      exact pow_le_pow_of_le_one positive.le cold (cost x)
    · simpa only [if_neg keep,mul_zero] using pos (P.record x)
  calc
    z^B * mass E z old ≤ ∑ x, w (P.record x) := by
      rw [mass,Finset.mul_sum]
      exact Finset.sum_le_sum (fun x _ => term x)
    _ = ∑ t ∈ Finset.univ.map P.record, w t := by simp
    _ ≤ ∑ t, w t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => pos t)
    _ = (2:K)^P.sites.card * mass E z (fun x => old x ∧ P.occurs x) := by
      rw [Fintype.sum_prod_type]
      simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
        Nat.cast_pow,Nat.cast_ofNat,← Finset.mul_sum,mass]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : old x ∧ P.occurs x <;> simp [h]

theorem conditional_avoidance (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : Pattern V) (s B : ℕ) (small : P.sites.card≤s) (cost : ∀ x, E (P.overwrite x) ≤ E x+B)
    (old : Spins V → Prop) (preserve : ∀ x, old x → old (P.overwrite x)) :
    mass E z (fun x => old x ∧ ¬P.occurs x) ≤ (1-z^B/(2:K)^s) * mass E z old := by
  have forced := force_mass E positive cold P B cost old preserve
  have scale : (2:K)^P.sites.card ≤ (2:K)^s := pow_le_pow_right₀ (by norm_num) small
  have cmp := forced.trans (mul_le_mul_of_nonneg_right scale (mass_nonneg E positive.le _))
  have prob : z^B/(2:K)^s * mass E z old ≤ mass E z (fun x => old x ∧ P.occurs x) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_comm (mass E z (fun x => old x ∧ P.occurs x))] using cmp
  rw [sub_mul,one_mul]
  linarith only [prob,split E z old P.occurs]

def avoids (P : I → Pattern V) (chosen : Finset I) (x : Spins V) := ∀ i ∈ chosen, ¬(P i).occurs x

theorem avoid_mass (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : I → Pattern V) (s B : ℕ) (apart : ∀ i j, i≠j → Disjoint (P i).sites (P j).sites)
    (small : ∀ i, (P i).sites.card≤s) (cost : ∀ i x, E ((P i).overwrite x) ≤ E x+B) (U : Finset I) :
    mass E z (avoids P U) ≤ (1-z^B/(2:K)^s)^U.card * mass E z (fun _ => True) := by
  classical
  have survival : 0≤1-z^B/(2:K)^s := by
    apply sub_nonneg.mpr
    apply (div_le_one (by positivity)).mpr
    exact (pow_le_one₀ positive.le cold).trans (one_le_pow₀ (by norm_num))
  induction U using Finset.induction_on with
  | empty =>
    have eq : avoids P ∅ = fun _ => True := by funext x; simp [avoids]
    simp [eq]
  | @insert i U fresh ih =>
    have preserve (x) (kept : avoids P U x) : avoids P U ((P i).overwrite x) := by
      intro j hj matchJ
      have ne : i≠j := fun e => fresh (e ▸ hj)
      exact kept j hj (((P i).other_unchanged _ (apart i j ne) x).mp matchJ)
    have join : avoids P (insert i U) = fun x => avoids P U x ∧ ¬(P i).occurs x := by
      funext x
      apply propext
      simp [avoids,and_comm]
    rw [join,Finset.card_insert_of_not_mem fresh,pow_succ]
    apply (conditional_avoidance E positive cold (P i) s B (small i) (cost i) _ preserve).trans
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left ih survival
      _ = _ := by ring

/-- At equilibrium every test is conditioned on avoiding the preceding blocks. -/
theorem avoidance [Fintype I] (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : I → Pattern V) (s B : ℕ) (apart : ∀ i j, i≠j → Disjoint (P i).sites (P j).sites)
    (small : ∀ i, (P i).sites.card≤s) (cost : ∀ i x, E ((P i).overwrite x) ≤ E x+B) :
    probability E z (fun x => ∀ i, ¬(P i).occurs x) ≤ (1-z^B/(2:K)^s)^(Fintype.card I) := by
  apply (div_le_iff₀ (total_pos E positive)).mpr
  have eq : avoids P Finset.univ = fun x => ∀ i, ¬(P i).occurs x := by funext x; simp [avoids]
  simpa only [eq,Finset.card_univ] using avoid_mass E positive cold P s B apart small cost Finset.univ

theorem event_bound [Fintype I] (E : Spins V → ℕ) {z : K} (positive : 0<z) (cold : z≤1)
    (P : I → Pattern V) (s B : ℕ) (apart : ∀ i j, i≠j → Disjoint (P i).sites (P j).sites)
    (small : ∀ i, (P i).sites.card≤s) (cost : ∀ i x, E ((P i).overwrite x) ≤ E x+B)
    (event : Spins V → Prop) (excludes : ∀ x, event x → ∀ i, ¬(P i).occurs x) :
    probability E z event ≤ (1-z^B/(2:K)^s)^(Fintype.card I) :=
  (div_le_div_of_nonneg_right (mass_mono E positive.le excludes) (total_pos E positive).le).trans
    (avoidance E positive cold P s B apart small cost)

end Weights

end

end PhysicalPnp.GibbsPatterns
