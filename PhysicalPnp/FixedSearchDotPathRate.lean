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

private theorem amortize (c d v S C : ℕ) (above : 4*d<c) (room : d*C<S) (best : v≤4*S+C) :
    d*v<c*S := by
  calc
    _ ≤ d*(4*S+C) := Nat.mul_le_mul_left _ best
    _ = (4*d)*S+d*C := by ring
    _ < (4*d)*S+S := Nat.add_lt_add_left room _
    _ = (4*d+1)*S := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ above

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
  · exact amortize c d _ S C above atUpper best

theorem least_mono : Monotone least := by
  intro n m nm
  obtain ⟨c,len,works⟩ := least_attained m
  rw [←len]
  exact least_le n c (fun k g a b fits => works k g a b (fits.trans nm))

private theorem exponential (j : ℕ) : 2^j ≤ DotRadius.cutoff j := by
  unfold DotRadius.cutoff DotRadius.span
  rw [pow_succ]
  omega

/-- Select the last index before the first cutoff that exceeds N. No
monotonicity of the cutoff sequence is required. -/
theorem bracket (J N : ℕ) (large : 5000*(J+1)^2*2^J ≤ N) :
    ∃ j≥J, DotRadius.cutoff j ≤ N ∧ N ≤ 40000*(j+1)^2*2^j := by
  have beyond : ∃ t, N < DotRadius.cutoff t := ⟨N,Nat.lt_two_pow_self.trans_le (exponential N)⟩
  let t := Nat.find beyond
  have high : N < DotRadius.cutoff t := Nat.find_spec beyond
  have late : J < t := by
    by_contra no
    have le := le_of_not_gt no
    have first : 5000*(t+1)^2*2^t ≤ 5000*(J+1)^2*2^J :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_right (by decide) le)
    exact Nat.not_lt_of_ge ((DotRadius.cutoff_bound t).trans (first.trans large)) high
  let j := t-1
  have next : t=j+1 := by dsimp [j]; omega
  have earlier : DotRadius.cutoff j ≤ N := le_of_not_gt (Nat.find_min beyond (show j<t by omega))
  refine ⟨j,by omega,earlier,?_⟩
  calc
    _ ≤ 5000*(t+1)^2*2^t := high.le.trans (DotRadius.cutoff_bound t)
    _ ≤ 5000*(2*(j+1))^2*(2^j*2) := by
      rw [next,pow_succ 2 j]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by ring

/-- The lower profile holds even without a uniform efficient predictor. -/
theorem lower_all (a b : ℕ) (below : a<4*b) :
    ∃ N₀, ∀ N≥N₀, a*(N+1).size < b*least N := by
  let J := DotRadiusGrowth.threshold 40000 a
  refine ⟨5000*(J+1)^2*2^J,fun N large => ?_⟩
  obtain ⟨j,late,prev,cap⟩ := bracket J N large
  have floor := (least_lower j).trans_le (least_mono prev)
  have near := DotRadiusGrowth.of_bound 40000 a b j N below late cap
  exact near.trans_lt (Nat.mul_lt_mul_of_pos_left floor (by omega))

/-- The same lower and upper slopes hold at every sufficiently large raw
cutoff, including those between consecutive explicit hard populations. -/
theorem rate_all (predicts : Predicts M K) (a b c d : ℕ)
    (below : a<4*b) (above : 4*d<c) :
    ∃ N₀, ∀ N≥N₀, a*(N+1).size < b*least N ∧ d*least N < c*(N+1).size := by
  obtain ⟨C,common⟩ := upper predicts
  obtain ⟨L,lo⟩ := lower_all a b below
  refine ⟨max L (2^(d*C)),fun N large => ⟨lo N ((le_max_left _ _).trans large),?_⟩⟩
  have room : d*C < (N+1).size :=
    Nat.lt_size.mpr (((le_max_right _ _).trans large).trans (Nat.le_succ N))
  obtain ⟨code,len,works⟩ := common N
  exact amortize c d _ _ C above room ((least_le N code works).trans len)

private theorem limit_of_rates (length bits : ℕ → ℕ) (bitsPos : ∀ j, 0<bits j)
    (bounds : ∀ a b c d : ℕ, a<4*b → 4*d<c → ∃ J, ∀ j≥J,
      a*bits j < b*length j ∧ d*length j < c*bits j) :
    Filter.Tendsto (fun j : ℕ => (length j:ℝ)/(bits j:ℝ)) Filter.atTop (nhds 4) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨k,fine⟩ := exists_nat_one_div_lt pos
  have scale : (0:ℝ)<k+1 := by positivity
  have eps := (div_lt_iff₀ scale).mp fine
  obtain ⟨J,eventual⟩ := bounds (4*k+3) (k+1) (4*k+5) (k+1) (by omega) (by omega)
  refine ⟨J,fun j large => ?_⟩
  let X : ℝ := length j
  let S : ℝ := bits j
  let R := X/S
  have sizePos : (0:ℝ) < (bits j:ℝ) := by exact_mod_cast bitsPos j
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

/-- Along the explicit cutoffs, the shortest common description length
divided by the bit length of the cutoff tends to four. -/
theorem tendsto_rate (predicts : Predicts M K) :
    Filter.Tendsto (fun j : ℕ =>
      (least (DotRadius.cutoff j):ℝ) / ((DotRadius.cutoff j+1).size:ℝ))
      Filter.atTop (nhds 4) :=
  limit_of_rates _ _ (fun j => Nat.zero_lt_of_lt (cutoff_bits j)) (rate predicts)

/-- The limit is four through all raw cutoffs, without selecting a subsequence. -/
theorem tendsto_all (predicts : Predicts M K) :
    Filter.Tendsto (fun N : ℕ => (least N:ℝ) / ((N+1).size:ℝ)) Filter.atTop (nhds 4) :=
  limit_of_rates least _ (fun N => Nat.size_pos.mpr (Nat.succ_pos N)) (rate_all predicts)

end PhysicalPnp.FixedSearch.DotPath
