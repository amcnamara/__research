import PhysicalPnp.RobustRibbon
import PhysicalPnp.RobustWitnessRaw

/-! A bounded one-dimensional parameter for all satisfying assignments.
Iterating one public piecewise-linear fold gives each Boolean word a
separate interval. A final unconstrained parameter supplies the sign change. -/

namespace PhysicalPnp.FoldedSAT

open RobustWitness (Formula)
open RobustRibbon (Interval)
open CubeFaceZero

section Gates
variable {K : Type*} [Field K] [LinearOrder K]

def fold (x : K) : K := min 1 (min (4*x) (4*(1-x)))
def select (x : K) : K := max 0 (min 1 (2*x-1/2))
def values (n : ℕ) (x : K) (i : Fin n) := select (fold^[i.val] x)
def signal (F : Formula n) (x : K) := RobustWitness.field F (values n x, fold^[n] x)

end Gates

noncomputable section

theorem fold_inside {x : ℝ} (hx : x ∈ Set.Icc 0 1) : fold x ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (le_min (mul_nonneg (by norm_num) hx.1)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2))), min_le_left ..⟩

private theorem select_inside (t : ℝ) : select t ∈ Set.Icc 0 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

private theorem iterate_inside (x : Interval) (n : ℕ) : fold^[n] x.val ∈ Set.Icc 0 1 := by
  induction n with
  | zero => exact x.2
  | succ n ih => rw [Function.iterate_succ_apply']; exact fold_inside ih

theorem continuous_fold : Continuous (fold : ℝ → ℝ) := continuous_const.min
  ((continuous_const.mul continuous_id).min (continuous_const.mul (continuous_const.sub continuous_id)))

theorem continuous_select : Continuous (select : ℝ → ℝ) := continuous_const.max
  (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))

theorem continuous_signal (F : Formula n) : Continuous (signal (K:=ℝ) F) :=
  (RobustWitness.continuous F).comp ((continuous_pi (fun i : Fin n =>
    continuous_select.comp (continuous_fold.iterate i.val))).prodMk (continuous_fold.iterate n))

def branch (b : Bool) (t : Interval) : Interval :=
  ⟨if b then 1-t.val/4 else t.val/4, by
    obtain ⟨lo,hi⟩ := t.2
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> constructor <;> linarith⟩

theorem inverse (b : Bool) (t : Interval) :
    fold (branch b t).val = t.val ∧ select (branch b t).val = if b then 1 else 0 := by
  obtain ⟨lo,hi⟩ := t.2
  cases b
  · simp only [branch,Bool.false_eq_true,↓reduceIte,fold,select]
    rw [min_eq_left (by linarith : 4*(t.val/4) ≤ 4*(1-t.val/4)),
      min_eq_right (by linarith : 4*(t.val/4) ≤ 1),
      min_eq_right (by linarith : 2*(t.val/4)-1/2 ≤ 1), max_eq_left (by linarith)]
    exact ⟨by linarith,rfl⟩
  · simp only [branch,↓reduceIte,fold,select]
    rw [min_eq_right (by linarith : 4*(1-(1-t.val/4)) ≤ 4*(1-t.val/4)),
      min_eq_right (by linarith : 4*(1-(1-t.val/4)) ≤ 1),
      min_eq_left (by linarith : 1 ≤ 2*(1-t.val/4)-1/2), max_eq_right zero_le_one]
    exact ⟨by linarith,rfl⟩

def pack : (n : ℕ) → (Fin n → Bool) → Interval → Interval
  | 0,_,t => t
  | n+1,s,t => branch (s 0) (pack n (s ∘ Fin.succ) t)

theorem itinerary (s : Fin n → Bool) (t : Interval) :
    values n (pack n s t).val = RobustWitness.corner s ∧ fold^[n] (pack n s t).val = t.val := by
  induction n with
  | zero => exact ⟨funext (fun i => Fin.elim0 i),rfl⟩
  | succ n ih =>
    have tail := ih (s ∘ Fin.succ)
    have step := inverse (s 0) (pack n (s ∘ Fin.succ) t)
    constructor
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact step.2
      · change select (fold^[j.val+1] (pack (n+1) s t).val)=_
        rw [Function.iterate_succ_apply,pack,step.1]
        exact congrFun tail.1 j
    · rw [Function.iterate_succ_apply,pack,step.1]
      exact tail.2

theorem live (F : Formula n) (s : Fin n → Bool) (yes : F.eval s = true) (t : Interval) :
    signal F (pack n s t).val = 2*t.val-1 := by
  rcases itinerary s t with ⟨hs,ht⟩
  rw [signal,hs,ht,RobustWitness.corner_path F s yes]

theorem disjoint {s t : Fin n → Bool} {a b : Interval} (same : pack n s a = pack n t b) : s = t := by
  have corners := (itinerary s a).1.symm.trans (same ▸ (itinerary t b).1)
  funext i
  have eq := congrFun corners i
  cases h : s i <;> cases h' : t i <;> simp_all [RobustWitness.corner]

/-- The entire three-component field uses a single folded axis. -/
def device (F : Formula n) := RobustRibbon.field (fun x => signal F x.val)

theorem continuous_device (F : Formula n) : Continuous (device F) :=
  RobustRibbon.continuous_field ((continuous_signal F).comp continuous_subtype_val)

theorem no_signal (F : Formula n) (no : ¬ ∃ s, F.eval s = true) (x : Interval) : 1 ≤ signal F x.val :=
  RobustWitness.no_gap F no _ ⟨fun _ => select_inside _,iterate_inside x n⟩

theorem robust_iff (F : Formula n) {α : ℝ} (nonneg : 0 ≤ α) (top : α ≤ 1) :
    Robust α (device F) ↔ ∃ s, F.eval s = true := by
  rw [device,RobustRibbon.robust_iff (fun x : Interval => signal F x.val) ((continuous_signal F).comp continuous_subtype_val) nonneg top]
  constructor
  · rintro ⟨⟨x,hx⟩,_⟩
    by_contra none
    exact (by linarith [no_signal F none x] : False)
  · rintro ⟨s,yes⟩
    let a : Interval := ⟨0,by norm_num⟩
    let b : Interval := ⟨1,by norm_num⟩
    refine ⟨⟨pack n s a,?_⟩,⟨pack n s b,?_⟩⟩
    · change signal F (pack n s a).val ≤ -α
      rw [live F s yes]
      dsimp [a]
      linarith
    · change α ≤ signal F (pack n s b).val
      rw [live F s yes]
      dsimp [b]
      linarith

theorem raw (w : Word) : Robust 1 (device (RobustWitness.load w).source) ↔ HistoryCNF.BinarySAT w :=
  (robust_iff _ zero_le_one le_rfl).trans (RobustWitness.load_sat w)

end
end PhysicalPnp.FoldedSAT
