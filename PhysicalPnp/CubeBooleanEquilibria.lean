import PhysicalPnp.CubeFaceZero
import PhysicalPnp.RobustWitnessRaw

/-! A square vector field with one isolated equilibrium per satisfying
assignment. Each Boolean chamber maps a full closed subcube onto the
target box. All coordinates of a perturbation may depend on all inputs. -/

namespace PhysicalPnp.CubeBooleanEquilibria

open CubeFaceZero

noncomputable section
open RobustWitness (Formula score corner score_corner)
open private conjunction_continuous from PhysicalPnp.RobustWitnessField

def splitValue (r : ℝ) := 8 * |r - 1/2| - 2
def saturate (r : ℝ) := max 0 (min 1 (4*r - 3/2))

/-- A reversal in the lower chamber makes the same affine formula valid
in both chambers. -/
def site (bit : Bool) (t : ℝ) := if bit then 5/8 + t/4 else 3/8 - t/4

private theorem site_bounds (b : Bool) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    site b t ∈ Set.Icc 0 1 := by
  obtain ⟨lo,hi⟩ := ht
  cases b <;> simp only [site, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

theorem site_value (b : Bool) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    splitValue (site b t) = 2*t-1 ∧ saturate (site b t) = (if b then 1 else 0) := by
  obtain ⟨lo,hi⟩ := ht
  cases b
  · simp only [site,Bool.false_eq_true,↓reduceIte,splitValue,saturate]
    rw [abs_of_nonpos (by linarith),min_eq_right (by linarith),max_eq_left (by linarith)]
    exact ⟨by linarith,rfl⟩
  · simp only [site,↓reduceIte,splitValue,saturate]
    rw [abs_of_nonneg (by linarith),min_eq_left (by linarith),max_eq_right zero_le_one]
    exact ⟨by linarith,rfl⟩

def chamber (s : Fin n → Bool) (u : Cube (n+1)) : Cube (n+1) :=
  let v : Fin (n+1) → ℝ := Fin.lastCases (u.val (Fin.last n))
    (fun i => site (s i) (u.val i.castSucc))
  have hv (j) : v j ∈ Set.Icc 0 1 := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [v,Fin.lastCases_last]
      exact ⟨u.2.1 _,u.2.2 _⟩
    · simp only [v,Fin.lastCases_castSucc]
      exact site_bounds _ ⟨u.2.1 _,u.2.2 _⟩
  ⟨v, fun j => (hv j).1, fun j => (hv j).2⟩

@[simp] theorem last_chamber (s : Fin n → Bool) (u : Cube (n+1)) :
    (chamber s u).val (Fin.last n) = u.val (Fin.last n) := by simp [chamber]

@[simp] theorem inner_chamber (s : Fin n → Bool) (u : Cube (n+1)) (i : Fin n) :
    (chamber s u).val i.castSucc = site (s i) (u.val i.castSucc) := by simp [chamber]

private theorem continuous_axis (i : Fin n) : Continuous (fun x : Cube n => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem continuous_chamber (s : Fin n → Bool) : Continuous (chamber s) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.lastCases_last]
    exact continuous_axis (Fin.last n)
  · simp only [Fin.lastCases_castSucc]
    change Continuous (fun x : Cube (n+1) => site (s i) (x.val i.castSucc))
    cases h : s i
    · exact continuous_const.sub ((continuous_axis i.castSucc).div_const 4)
    · exact continuous_const.add ((continuous_axis i.castSucc).div_const 4)

def state (x : Cube (n+1)) (i : Fin n) := saturate (x.val i.castSucc)

def field (F : Formula n) (x : Cube (n+1)) : Fin (n+1) → ℝ :=
  Fin.lastCases (2*x.val (Fin.last n)+1-2*score F (state x))
    (fun i => splitValue (x.val i.castSucc))

private theorem continuous_state : Continuous (@state n) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : Cube (n+1) => max 0 (min 1 (4*x.val i.castSucc-3/2)))
  exact continuous_const.max (continuous_const.min ((continuous_const.mul
    (continuous_axis i.castSucc)).sub continuous_const))

theorem continuous_field (F : Formula n) : Continuous (field F) := by
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [field,Fin.lastCases_last]
    change Continuous (fun x : Cube (n+1) => 2*x.val (Fin.last n)+1-2*score F (state x))
    exact ((continuous_const.mul (continuous_axis _)).add continuous_const).sub
      (continuous_const.mul ((conjunction_continuous (RobustWitness.program F)).comp continuous_state))
  · simp only [field,Fin.lastCases_castSucc]
    change Continuous (fun x : Cube (n+1) => 8*|x.val i.castSucc-1/2|-2)
    exact (continuous_const.mul ((continuous_axis _).sub continuous_const).abs).sub continuous_const

theorem chamber_state (s : Fin n → Bool) (u : Cube (n+1)) : state (chamber s u) = corner s := by
  funext i
  simp only [state, corner, inner_chamber]
  exact (site_value (s i) ⟨u.2.1 i.castSucc,u.2.2 i.castSucc⟩).2

theorem chamber_field (F : Formula n) (s : Fin n → Bool) (yes : F.eval s = true)
    (u : Cube (n+1)) (j : Fin (n+1)) : field F (chamber s u) j = 2*u.val j-1 := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [field, Fin.lastCases_last, last_chamber]
    change 2*u.val (Fin.last n)+1-2*score F (state (chamber s u)) = _
    rw [chamber_state, score_corner, yes]
    norm_num
    ring
  · simp only [field, Fin.lastCases_castSucc, inner_chamber]
    exact (site_value (s i) ⟨u.2.1 i.castSucc,u.2.2 i.castSucc⟩).1

/-- Even at the closed radius one there is a perturbed equilibrium in
each individual satisfying chamber. -/
theorem robust_chamber (F : Formula n) (s : Fin n → Bool) (yes : F.eval s = true)
    (g : Cube (n+1) → Fin (n+1) → ℝ) (hg : Continuous g) (err : Within 1 g (field F)) :
    ∃ u, g (chamber s u) = 0 := by
  apply face_zero (g ∘ chamber s) (hg.comp (continuous_chamber s))
  · intro x i lo
    have e := (abs_le.mp (err (chamber s x) i)).2
    rw [chamber_field F s yes, lo] at e
    change g (chamber s x) i ≤ 0
    linarith
  · intro x i hi
    have e := (abs_le.mp (err (chamber s x) i)).1
    rw [chamber_field F s yes, hi] at e
    change 0 ≤ g (chamber s x) i
    linarith

end

end PhysicalPnp.CubeBooleanEquilibria
