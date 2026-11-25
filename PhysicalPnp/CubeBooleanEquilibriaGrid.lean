import PhysicalPnp.CubeBooleanEquilibriaWork
import PhysicalPnp.RobustGridSampler

/-! Evaluate the square SAT field exactly at rational grid points.
Twenty intervals per direction suffice for the general sampler.
Its potential site count exposes the growth in dimension. -/

namespace PhysicalPnp.CubeBooleanEquilibria

open CubeFaceZero RobustGridSampler
open RobustWitness (Formula load)

private theorem castScore (F : Formula n) (v : Fin n → ℚ) :
    ((RobustWitness.score F v : ℚ) : ℝ) = RobustWitness.score F (fun i => (v i : ℝ)) := by
  have lit (l : Fin n × Bool) : ((RobustWitness.literal l v : ℚ) : ℝ) =
      RobustWitness.literal l (fun i => (v i : ℝ)) := by
    obtain ⟨i,b⟩ := l
    cases b <;> simp [RobustWitness.literal]
  have row (c : Std.Sat.CNF.Clause (Fin n)) : ((RobustWitness.row c v : ℚ) : ℝ) =
      RobustWitness.row c (fun i => (v i : ℝ)) := by
    induction c with
    | nil => simp [RobustWitness.row]
    | cons l ls ih => simp only [RobustWitness.row,Rat.cast_max,lit,ih]
  have conjunction (cs : Formula n) : ((RobustWitness.conjunction cs v : ℚ) : ℝ) =
      RobustWitness.conjunction cs (fun i => (v i : ℝ)) := by
    induction cs with
    | nil => simp [RobustWitness.conjunction]
    | cons c cs ih => simp only [RobustWitness.conjunction,Rat.cast_min,row,ih]
  exact conjunction _

private theorem lookupQ (v : Fin n → ℚ) (i : Fin n) : (Vector.ofFn v).get i = v i := by
  change (Vector.ofFn v)[i.val] = v i
  simp

def oracle (F : Formula n) (q : Grid (n+1) m) : Vector ℚ (n+1) :=
  (report F (coordinate q)).value

theorem oracle_exact (F : Formula n) {m : ℕ} (hm : 0 < m) (q : Grid (n+1) m) (j : Fin (n+1)) :
    (((oracle F q).get j : ℚ) : ℝ) = field F (point hm q) j := by
  simp only [oracle,report,lookupQ,RobustWitness.report_value,RobustWitness.field]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.lastCases_last,field,Prod.fst,Prod.snd,Rat.cast_add,Rat.cast_mul,
      Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,Rat.cast_min,
      Rat.cast_max,castScore,rational_point hm]
    have same : (fun i : Fin n => (((max 0 (min 1 (4*coordinate q i.castSucc-3/2))) : ℚ) : ℝ)) =
        state (point hm q) := by
      funext i
      simp [state,saturate,rational_point hm]
    simp only [Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one,Rat.cast_sub,Rat.cast_mul,
      Rat.cast_div,Rat.cast_ofNat,rational_point hm] at same
    rw [same]
    ring
  · simp [field,splitValue,rational_point hm]

theorem accurate (F : Formula n) {m : ℕ} (hm : 0 < m) : Accurate hm (field F) (oracle F) := by
  intro q i
  rw [oracle_exact,sub_self,abs_zero]
  norm_num

theorem root_iff (F : Formula n) : Root (field F) ↔ ∃ s, F.eval s = true := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨read x,((zero_iff F x).mp hx).1⟩
  · rintro ⟨s,yes⟩
    exact ⟨center s,(zero_iff _ _).mpr (by rw [read_center]; exact ⟨yes,rfl⟩)⟩

/-- The fixed spacing and the per-sample arithmetic budget leave the number
of potential grid sites as the dimension-dependent cost. -/
theorem raw_grid (w : Word) :
    (find (oracle (m:=20) (load w).source)).isSome = true ↔ HistoryCNF.BinarySAT w := by
  let F := (load w).source
  have promise : Root (field F) ∨ Gap (field F) := by
    by_cases yes : ∃ s, F.eval s = true
    · exact Or.inl ((root_iff F).mpr yes)
    · exact Or.inr (no_gap F yes)
  exact (promised (by decide : 0<20) (field F) (lipschitz F) (by norm_num)
    (oracle F) (accurate F _) promise).trans ((root_iff F).trans (RobustWitness.load_sat w))

theorem grid_size (n : ℕ) : Fintype.card (Grid (n+1) 20) = 21^(n+1) := RobustGridSampler.count _ _

end PhysicalPnp.CubeBooleanEquilibria
