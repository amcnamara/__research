import PhysicalPnp.FoldedSATResolution

/-! A decision-only analog query. Below the Boolean decoding threshold,
all exact probe responses equal a single common field. Above it, the
query point itself determines one satisfying assignment. -/

namespace PhysicalPnp.FoldedSAT.Probe

open RobustWitness (Formula score)
open RobustRibbon (Interval)
open CubeFaceZero

section Gates
variable {K : Type*} [Field K] [LinearOrder K]

def base (n : ℕ) (x : K) := 3 + 2*fold^[n] x
def signal (F : Formula n) (x : K) := base n x - 4*max 0 (2*score F (values n x)-1)

end Gates

noncomputable section

def device (F : Formula n) := RobustRibbon.field (fun t => signal F t.val)
def baseline (n : ℕ) := RobustRibbon.field (fun t => base n t.val)
def key (n : ℕ) (x : Cube 3) := RobustWitness.decode (values n (x.val 0))

open private conjunction_continuous from PhysicalPnp.RobustWitnessField

theorem continuous_signal (F : Formula n) : Continuous (signal (K:=ℝ) F) := by
  have bits : Continuous (values (K:=ℝ) n) :=
    continuous_pi (fun i : Fin n => continuous_select.comp (continuous_fold.iterate i.val))
  have scored : Continuous (fun t => score F (values n t)) :=
    (conjunction_continuous (RobustWitness.program F)).comp bits
  exact (continuous_const.add (continuous_const.mul (continuous_fold.iterate n))).sub
    (continuous_const.mul (continuous_const.max ((continuous_const.mul scored).sub continuous_const)))

theorem common_signal (F : Formula n) (t : ℝ) (reject : F.eval (RobustWitness.decode (values n t)) = false) :
    signal F t = base n t := by
  have low : score F (values n t) ≤ 1/2 := le_of_not_gt (fun high =>
    Bool.noConfusion (reject.symm.trans (RobustWitness.decode_model _ _ high)))
  unfold signal
  rw [max_eq_left (by linarith)]
  ring

theorem common_answer (F : Formula n) (x : Cube 3) (reject : F.eval (key n x) = false) :
    device F x = baseline n x := by
  have same := common_signal F (x.val 0) reject
  change ![signal F (x.val 0),_,_] = ![base n (x.val 0),_,_]
  rw [same]

theorem live_signal (F : Formula n) (s : Fin n → Bool) (yes : F.eval s = true) (t : Interval) :
    signal F (pack n s t).val = 2*t.val-1 := by
  obtain ⟨bits,tip⟩ := itinerary s t
  simp only [signal,base,bits,tip,RobustWitness.score_corner,yes,↓reduceIte]
  norm_num
  ring

theorem base_positive (n : ℕ) (t : Interval) : 3 ≤ base n t.val := by
  have inside (m : ℕ) : fold^[m] t.val ∈ Set.Icc 0 1 := by
    induction m with
    | zero => exact t.2
    | succ m ih => rw [Function.iterate_succ_apply']; exact fold_inside ih
  unfold base
  linarith [(inside n).1]

theorem nominal_iff (F : Formula n) : Robust 1 (device F) ↔ ∃ s, F.eval s = true := by
  rw [device,RobustRibbon.robust_iff (fun t : Interval => signal F t.val)
    ((continuous_signal F).comp continuous_subtype_val) zero_le_one le_rfl]
  constructor
  · rintro ⟨⟨t,low⟩,_⟩
    by_contra none
    have no : F.eval (RobustWitness.decode (values n t.val)) = false :=
      Bool.eq_false_iff.mpr (fun y => none ⟨_,y⟩)
    change signal F t.val ≤ -1 at low
    rw [common_signal F t.val no] at low
    linarith [base_positive n t]
  · rintro ⟨s,yes⟩
    let l : Interval := ⟨0,by norm_num⟩
    let u : Interval := ⟨1,by norm_num⟩
    refine ⟨⟨pack n s l,?_⟩,⟨pack n s u,?_⟩⟩
    · change signal F (pack n s l).val ≤ -1
      rw [live_signal F s yes]; norm_num [l]
    · change 1 ≤ signal F (pack n s u).val
      rw [live_signal F s yes]; norm_num [u]

theorem raw (w : Word) : Robust 1 (device (RobustWitness.load w).source) ↔ HistoryCNF.BinarySAT w :=
  (nominal_iff _).trans (RobustWitness.load_sat w)

end
end PhysicalPnp.FoldedSAT.Probe
