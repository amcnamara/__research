import PhysicalPnp.FixedSearchDotPathCover
import Mathlib.Topology.Instances.Real.Lemmas

/-! Length of a shortest common description for the entire spaced family at
a raw cutoff. Existence at each finite cutoff follows from checked search and
the uniqueness of the packed witness, independently of the speed of any
uniform reader. -/
namespace PhysicalPnp.FixedSearch.DotPath

open QuantumRawParity (Bits)
open ClockedDescription (decode)
open OracleCantorCode (rank)

theorem returned (g : ℕ) (a b : Bits n) {c w : Word}
    (reported : decode c (DotSpacer.file g a b)=some w) : w=List.ofFn (DotWitness.witness a b) := by
  let i := (rank c).unpair.1
  let u := (rank c).unpair.2
  change (if i≤u then trial (Program.answer (catalog i) u) (DotSpacer.file g a b) else none)=some w at reported
  split at reported
  next =>
    obtain ⟨p,parsed,len,valid⟩ := sound _ reported
    rw [DotSpacer.parsed] at parsed
    cases parsed
    have dense : (DotSpacer.formula g a b).eval (assignment w ∘ Padded.coordinate)=true := by
      simpa [Padded.dense,Std.Sat.CNF.eval_relabel] using valid
    have fixed := (DotSpacer.forced g a b _).mp dense
    apply List.ext_getElem
    · simpa using len
    · intro j hj hv
      let s : Fin (DotWitness.width n) := ⟨j,by simpa using hv⟩
      have hit := congrFun fixed s
      rw [List.getElem_ofFn]
      simpa [s,Padded.coordinate,assignment,List.getElem?_eq_getElem hj] using hit
  next => contradiction

theorem exists_length (N : ℕ) : ∃ l : ℕ, ∃ c : Word, c.length=l ∧ Covers N c := by
  obtain ⟨c,all⟩ := ClockedDescription.common_at_cutoff N
  refine ⟨c.length,c,rfl,?_⟩
  intro n g a b fits
  obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp ((all _ fits).mpr (DotSpacer.satisfiable g a b))
  exact hit.trans (congrArg some (returned g a b hit))

/-- Length of the shortest actual binary description covering every member
of the family whose raw length is at most N. -/
noncomputable def least (N : ℕ) : ℕ := by classical exact Nat.find (exists_length N)

theorem least_attained (N : ℕ) : ∃ c : Word, c.length=least N ∧ Covers N c := by
  classical
  exact Nat.find_spec (exists_length N)

theorem least_le (N : ℕ) (c : Word) (works : Covers N c) : least N ≤ c.length := by
  classical
  exact Nat.find_min' (exists_length N) ⟨c,rfl,works⟩

theorem least_lower (j : ℕ) : 4*j+3 < least (DotRadius.cutoff j) := by
  obtain ⟨c,len,works⟩ := least_attained (DotRadius.cutoff j)
  exact len ▸ lower j c works

/-- The bit-length denominator diverges on the actual raw cutoffs. -/
theorem cutoff_bits (j : ℕ) : j < (DotRadius.cutoff j+1).size := by
  apply Nat.lt_size.mpr
  unfold DotRadius.cutoff DotRadius.span
  rw [pow_succ]
  omega

/-- Integer form of convergence to four. The lower and upper rational
slopes can be chosen independently. -/
theorem rate (predicts : Predicts M K) (a b c d : ℕ)
    (below : a<4*b) (above : 4*d<c) :
    ∃ J, ∀ j≥J, let N := DotRadius.cutoff j
      a*(N+1).size < b*least N ∧ d*least N < c*(N+1).size := by
  obtain ⟨C,common⟩ := upper predicts
  refine ⟨max (DotRadiusGrowth.threshold 5000 a) (d*C),fun j large => ?_⟩
  let N := DotRadius.cutoff j
  let S := (N+1).size
  have grows : j<S := cutoff_bits j
  have atLower := (le_max_left _ _).trans large
  have atUpper : d*C < S := lt_of_le_of_lt ((le_max_right _ _).trans large) grows
  obtain ⟨code,length,works⟩ := common N
  have best : least N ≤ 4*S+C := (least_le N code works).trans length
  constructor
  · have near := DotRadiusGrowth.of_bound 5000 a b j N below atLower (DotRadius.cutoff_bound j)
    have pos : 0<b := by omega
    exact lt_of_le_of_lt near (Nat.mul_lt_mul_of_pos_left (least_lower j) pos)
  · calc
      d*least N ≤ d*(4*S+C) := Nat.mul_le_mul_left _ best
      _ = (4*d)*S+d*C := by ring
      _ < (4*d)*S+S := Nat.add_lt_add_left atUpper _
      _ = (4*d+1)*S := by ring
      _ ≤ c*S := Nat.mul_le_mul_right _ above

/-- Along the explicit cutoffs, the actual shortest common description length
divided by the bit length of the cutoff tends to four. -/
theorem tendsto_rate (predicts : Predicts M K) :
    Filter.Tendsto (fun j : ℕ =>
      (least (DotRadius.cutoff j):ℝ) / ((DotRadius.cutoff j+1).size:ℝ))
      Filter.atTop (nhds 4) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨k,fine⟩ := exists_nat_one_div_lt pos
  have scale : (0:ℝ)<k+1 := by positivity
  have eps := (div_lt_iff₀ scale).mp fine
  obtain ⟨J,eventual⟩ := rate predicts (4*k+3) (k+1) (4*k+5) (k+1) (by omega) (by omega)
  refine ⟨J,fun j large => ?_⟩
  let X : ℝ := least (DotRadius.cutoff j)
  let S : ℝ := (DotRadius.cutoff j+1).size
  let R := X/S
  have sizePos : (0:ℝ) < ((DotRadius.cutoff j+1).size:ℝ) :=
    by exact_mod_cast (Nat.zero_lt_of_lt (cutoff_bits j))
  have positive : 0<S := sizePos
  have cancel : R*S=X := div_mul_cancel₀ X positive.ne'
  obtain ⟨low,high⟩ := eventual j large
  have lowerReal : (4*(k:ℝ)+3)*S < ((k:ℝ)+1)*X := by
    dsimp only [S,X]; exact_mod_cast low
  have upperReal : ((k:ℝ)+1)*X < (4*(k:ℝ)+5)*S := by
    dsimp only [S,X]; exact_mod_cast high
  have lo : 4*(k:ℝ)+3 < ((k:ℝ)+1)*R := by
    apply (mul_lt_mul_iff_of_pos_right positive).mp
    simpa only [mul_assoc,cancel] using lowerReal
  have hi : ((k:ℝ)+1)*R < 4*(k:ℝ)+5 := by
    apply (mul_lt_mul_iff_of_pos_right positive).mp
    simpa only [mul_assoc,cancel] using upperReal
  rw [Real.dist_eq,abs_lt]
  change -ε < R-4 ∧ R-4 < ε
  constructor
  · apply (mul_lt_mul_iff_of_pos_right scale).mp
    nlinarith only [lo,eps]
  · apply (mul_lt_mul_iff_of_pos_right scale).mp
    nlinarith only [hi,eps]

end PhysicalPnp.FixedSearch.DotPath
