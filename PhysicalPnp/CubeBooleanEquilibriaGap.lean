import PhysicalPnp.CubeBooleanEquilibria

/-! Small residuals decode a Boolean witness. The unperturbed roots are
exactly the rational chamber centers and the uniform robustness radius is one. -/

namespace PhysicalPnp.CubeBooleanEquilibria

open CubeFaceZero
open RobustWitness (Formula score corner score_corner load)

noncomputable section

def bit (r : ℝ) := decide (1/2 < r)
def read (x : Cube (n+1)) (i : Fin n) := bit (x.val i.castSucc)

private theorem small_coordinate {r : ℝ} (small : |splitValue r| < 1) :
    saturate r = (if bit r then 1 else 0) := by
  obtain ⟨lower, _⟩ := abs_lt.mp small
  unfold splitValue at lower
  by_cases h : 1/2 < r
  · rw [abs_of_pos (sub_pos.mpr h)] at lower
    simp only [bit, h, decide_true, ↓reduceIte, saturate]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))] at lower
    simp only [bit, h, decide_false, Bool.false_eq_true, ↓reduceIte, saturate]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem decode_small (F : Formula n) (x : Cube (n+1))
    (small : ∀ j, |field F x j| < 1) : F.eval (read x) = true := by
  have decoded : state x = corner (read x) := by
    funext i
    exact small_coordinate (by simpa [field] using small i.castSucc)
  have last := (abs_lt.mp (small (Fin.last n))).2
  simp only [field, Fin.lastCases_last, decoded, score_corner] at last
  cases h : F.eval (read x)
  · simp only [h, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero] at last
    have positive : 0 ≤ x.val (Fin.last n) := x.2.1 _
    linarith
  · rfl

theorem no_gap (F : Formula n) (no : ¬∃ s, F.eval s = true) (x : Cube (n+1)) :
    ∃ j, 1 ≤ |field F x j| := by
  by_contra! all
  exact no ⟨read x, decode_small F x all⟩

def middle (n : ℕ) : Cube n := ⟨fun _ => 1/2, fun _ => by norm_num, fun _ => by norm_num⟩
def center (s : Fin n → Bool) := chamber s (middle (n+1))

private theorem coordinate_zero {r : ℝ} (zero : splitValue r = 0) :
    r = site (bit r) (1/2) := by
  unfold splitValue at zero
  by_cases h : 1/2 < r
  · rw [abs_of_pos (sub_pos.mpr h)] at zero
    simp only [bit,h,decide_true,site,↓reduceIte]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))] at zero
    simp only [bit,h,decide_false,site,Bool.false_eq_true,↓reduceIte]
    linarith

theorem read_center (s : Fin n → Bool) : read (center s) = s := by
  funext i
  cases h : s i <;> norm_num [read,center,inner_chamber,middle,bit,site,h]

theorem zero_iff (F : Formula n) (x : Cube (n+1)) :
    field F x = 0 ↔ F.eval (read x) = true ∧ x = center (read x) := by
  constructor
  · intro zero
    have small (i) : |field F x i| < 1 := by simp [zero]
    have yes := decode_small F x small
    refine ⟨yes,Subtype.ext (funext fun j => ?_)⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have vals : state x = corner (read x) := by
        funext i
        exact small_coordinate (by simpa [field] using small i.castSucc)
      have z : field F x (Fin.last n) = 0 := congrFun zero _
      simp only [field,Fin.lastCases_last,vals,score_corner,yes,↓reduceIte] at z
      simp only [center,last_chamber,middle]
      linarith
    · have z : field F x i.castSucc = 0 := congrFun zero _
      simpa [center,read,middle] using coordinate_zero (by simpa [field] using z)
  · rintro ⟨yes,eq⟩
    funext j
    calc field F x j = field F (center (read x)) j := congrArg (fun u => field F u j) eq
         _ = 2*(middle (n+1)).val j-1 := chamber_field F (read x) yes _ j
         _ = 0 := by norm_num [middle]

/-- Bijection between ordinary satisfying certificates and actual equilibria. -/
def rootEquiv (F : Formula n) : {x : Cube (n+1) // field F x = 0} ≃
    {s : Fin n → Bool // F.eval s = true} where
  toFun x := ⟨read x.val, ((zero_iff F x.val).mp x.2).1⟩
  invFun s := ⟨center s.val, (zero_iff F _).mpr (by rw [read_center]; exact ⟨s.2,rfl⟩)⟩
  left_inv x := Subtype.ext ((zero_iff F x.val).mp x.2).2.symm
  right_inv s := Subtype.ext (read_center s.val)

private theorem score_le_one (F : Formula n) (x : Fin n → ℝ) : score F x ≤ 1 := by
  have bound (cs : Formula n) : RobustWitness.conjunction cs x ≤ 1 := by
    induction cs with
    | nil => exact le_rfl
    | cons c cs ih => exact (min_le_right ..).trans ih
  exact bound _

private def shifted (F : Formula n) (α : ℝ) (x : Cube (n+1)) (j : Fin (n+1)) :=
  field F x j + (if j = Fin.last n then α else 0)

private theorem continuous_shifted (F : Formula n) (α : ℝ) : Continuous (shifted F α) :=
  continuous_pi fun i => ((continuous_apply i).comp (continuous_field F)).add continuous_const

theorem destroys_above_one (F : Formula n) {α : ℝ} (above : 1 < α) : ¬ Robust α (field F) := by
  intro robust
  obtain ⟨x,zero⟩ := robust (shifted F α) (continuous_shifted F α) (by
    intro x i
    by_cases last : i = Fin.last n <;> simp [shifted,last,abs_of_pos (lt_trans zero_lt_one above),
      (lt_trans zero_lt_one above).le])
  have last : shifted F α x (Fin.last n) = 0 := congrFun zero _
  simp only [shifted,field,Fin.lastCases_last,↓reduceIte] at last
  have scoreBound := score_le_one F (state x)
  have t : 0 ≤ x.val (Fin.last n) := x.2.1 _
  linarith

theorem robust_iff (F : Formula n) {α : ℝ} (nonneg : 0 ≤ α) :
    Robust α (field F) ↔ α ≤ 1 ∧ ∃ s, F.eval s = true := by
  constructor
  · intro h
    have bounded : α ≤ 1 := le_of_not_gt (fun big => destroys_above_one F big h)
    obtain ⟨x,hx⟩ := h _ (continuous_field F) (by intro x j; simpa using nonneg)
    exact ⟨bounded,read x,((zero_iff F x).mp hx).1⟩
  · rintro ⟨bounded,s,yes⟩ g hg err
    obtain ⟨u,hu⟩ := robust_chamber F s yes g hg (fun x i => (err x i).trans bounded)
    exact ⟨chamber s u,hu⟩

theorem raw_robust (w : Word) {α : ℝ} (nonneg : 0 ≤ α) :
    Robust α (field (load w).source) ↔ α ≤ 1 ∧ HistoryCNF.BinarySAT w := by
  rw [robust_iff _ nonneg, RobustWitness.load_sat]

end
end PhysicalPnp.CubeBooleanEquilibria
