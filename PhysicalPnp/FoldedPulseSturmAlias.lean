import PhysicalPnp.FoldedPulseSturm
import PhysicalPnp.FoldedPulseIntegral

/-! Refining a cell-centered midpoint grid to two sites per witness
chamber can delete every above-threshold pulse sample, even for a
tautology. The integer Sturm scan then reports zero on every formula. -/
namespace PhysicalPnp.FoldedSAT.Pulse.Sturm

open QuarterPulse (pulse child)
open RobustWitness (Formula)

noncomputable def twicePoint (n : ℕ) (i : ℤ) : ℝ := (2*i+1)/(4*4^n)

private theorem reflected_point (n : ℕ) (i : ℤ) :
    4*(1-twicePoint (n+1) i)=twicePoint n (8*(4:ℤ)^n-i-1) := by
  simp only [twicePoint,pow_succ,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_one]
  field_simp
  ring

private theorem direct_point (n : ℕ) (i : ℤ) : 4*twicePoint (n+1) i=twicePoint n i := by
  unfold twicePoint
  rw [pow_succ]
  ring

theorem doubled_samples (n : ℕ) (live : QuarterPulse.Assignment n→Bool) (i : ℤ) :
    pulse n live (twicePoint n i)≤1/2 := by
  induction n generalizing i with
  | zero =>
    by_cases lo:i<0
    · have hi : twicePoint 0 i≤0 := by
        have h:(i:ℝ)≤ -1:=by exact_mod_cast (show i≤ -1 by omega)
        unfold twicePoint
        norm_num
        linarith
      rw [QuarterPulse.outside 0 live _ (.inl hi)];norm_num
    by_cases hi : 2 ≤ i
    · have out : 1≤twicePoint 0 i := by
        have h:(2:ℝ)≤ i:=by exact_mod_cast hi
        unfold twicePoint
        norm_num
        linarith
      rw [QuarterPulse.outside 0 live _ (.inr out)];norm_num
    have cases' : i=0 ∨ i=1:=by omega
    rcases cases' with rfl|rfl <;> cases h:live Fin.elim0 <;>
      norm_num [twicePoint,QuarterPulse.zero_eq,QuarterPulse.tent,h]
  | succ n ih =>
    by_cases left : twicePoint (n+1) i≤1/4
    · rw [QuarterPulse.left n live left,direct_point];exact ih _ _
    by_cases right : 3/4≤twicePoint (n+1) i
    · rw [QuarterPulse.right n live right,reflected_point];exact ih _ _
    rw [QuarterPulse.gap n live (le_of_not_ge left) (le_of_not_ge right)];norm_num

theorem alias_value (F : Formula n) (i : ℕ) (inside : i<2*4^n) :
    value F (center (2*4^n) i)≤1/2 := by
  have pt : ((center (2*4^n) i : ℚ):ℝ)=twicePoint n i := by
    unfold center twicePoint
    push_cast
    ring
  have interior : twicePoint n i ∈ Set.Icc 0 1 := by
    have h : (i:ℝ)+1≤2*4^n:=by exact_mod_cast inside
    have pos : 0<(4:ℝ)*4^n:=by positivity
    exact ⟨by unfold twicePoint;positivity,(div_le_iff₀ pos).mpr (by push_cast;linarith)⟩
  let a:=2*(i:ℤ)+1
  let d:=2*(2*(4:ℤ)^n)
  have dpos:0<d:=by dsimp [d];positivity
  have pointq : Evaluator.Fixed.ratio d a=center (2*4^n) i := by
    simp [Evaluator.Fixed.ratio,center,d,a]
  have pointr : (Evaluator.Fixed.ratio d a:ℝ)=twicePoint n i := by
    rw [←pt,←pointq]
    simp [Evaluator.Fixed.ratio]
  have transfer : ((value F (center (2*4^n) i):ℚ):ℝ)=value F (twicePoint n i) := by
    rw [←pointq,←pointr,←Integer.exact_value (K:=ℚ) F dpos a,
      ←Integer.exact_value (K:=ℝ) F dpos a]
    simp [Evaluator.Fixed.ratio]
  have base:=doubled_samples n (fun s=>F.eval s) (i:ℤ)
  have bound : value F (twicePoint n i)≤1/2 :=
    (eq_tree F ⟨_,interior⟩).le.trans base
  have comparison : ((value F (center (2*4^n) i) : ℚ):ℝ)≤((1/2:ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using transfer.le.trans bound
  exact Rat.cast_le.mp comparison

/-- Every diagonal contribution from the shifted potential is nonnegative. -/
theorem free_lower (F : Formula n) {J : ℕ} (pos : 0<J) (i : ℕ)
    (small : value F (center J i)≤1/2) :
    (degree J i:ℤ)*bond J≤diagonal F J i := by
  have coeff:=bond_exact n pos
  have diag:=diagonal_exact F pos i
  let D : ℚ:=scale n J
  let A : ℚ:=diagonal F J i
  let B : ℚ:=bond J
  have dpos : 0<D:=by dsimp [D];exact_mod_cast scale_pos n pos
  have same : A/D=(degree J i:ℚ)*(B/D)+1/2-value F (center J i) := by
    change _=(degree J i:ℚ)* Evaluator.Fixed.ratio (scale n J) (bond J)+1/2-value F (center J i)
    rw [coeff]
    exact diag
  have h : (degree J i:ℚ)*B/D≤A/D := by rw [same];rw [mul_div_assoc];linarith
  have bound := (div_le_div_iff_of_pos_right dpos).mp h
  change (degree J i:ℚ)*(bond J:ℚ)≤(diagonal F J i:ℚ) at bound
  exact_mod_cast bound

private def Good (e : ℤ) (s : Scan) :=
  0<s.curr ∧ e*s.prev≤s.curr ∧ s.negative=false ∧ s.changes=0

private theorem interior_good {e a : ℤ} {s : Scan} (he : 0<e) (h : Good e s)
    (diag : 2*e≤a) : Good e (advance (e^2) a s) := by
  obtain ⟨pos,last,sign,changes⟩:=h
  have gain : e*s.curr≤a*s.curr-e^2*s.prev := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr last) he.le,
      mul_nonneg (sub_nonneg.mpr diag) pos.le]
  have positive := (mul_pos he pos).trans_le gain
  simp [Good,advance,positive.ne',not_lt.mpr positive.le,sign,changes,positive,gain,sub_pos.mp positive]

theorem scan_free_nonnegative (a : ℕ→ℤ) (e : ℤ) (positive : 0<e) {J : ℕ} (two : 2≤J)
    (lower : ∀i<J,(degree J i:ℤ)*e≤a i) :
    ((List.range J).foldl (fun s i=>advance (e^2) (a i) s) start).changes=0 := by
  let prefixRun (k : ℕ) := (List.range k).foldl (fun s i=>advance (e^2) (a i) s) start
  have step (k : ℕ) : prefixRun (k+1)=advance (e^2) (a k) (prefixRun k) := by simp [prefixRun,List.range_succ]
  have init (k : ℕ) : k+1<J → Good e (prefixRun (k+1)) := by
    induction k with
    | zero =>
      intro inside
      have first : e≤a 0:=by simpa [degree,inside] using lower 0 (by omega)
      have pos:=positive.trans_le first
      change Good e (advance (e^2) (a 0) start)
      simp [Good,advance,start,pos,pos.ne',not_lt.mpr pos.le,first]
    | succ k ih =>
      intro inside
      have allowed:=ih (by omega)
      have bound : 2*e≤a (k+1):=by simpa [degree,inside] using lower (k+1) (by omega)
      rw [step (k+1)]
      exact interior_good positive allowed bound
  let k:=J-2
  have last : k+1+1=J:=by dsimp [k];omega
  obtain ⟨pos,bound,sign,changes⟩:=init k (by omega)
  have d : e≤a (k+1) := by simpa [degree,last] using lower (k+1) (by omega)
  have nonneg : 0≤a (k+1)*(prefixRun (k+1)).curr-e^2*(prefixRun (k+1)).prev := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr bound) positive.le,
      mul_nonneg (sub_nonneg.mpr d) pos.le]
  change (prefixRun J).changes=0
  rw [←last,step,advance]
  dsimp only
  split <;> simp [not_lt.mpr nonneg,sign,changes]

/-- At exactly two samples per witness chamber no shifted eigenvalue is
strictly negative in the integer scan, for every formula and every n. -/
theorem doubled_zero (F : Formula n) : (report F (2*4^n)).changes=0 := by
  have large : 2≤2*4^n := by
    have pos : 0<(4:ℕ)^n:=by positivity
    omega
  exact scan_free_nonnegative (diagonal F _) (bond _) (by unfold bond;positivity) large
    (fun i hi=>free_lower _ (by omega) i (alias_value F i hi))

theorem raw_doubled_zero (w : Word) : (raw w (2*4^(RobustWitness.load w).names)).changes=0 :=
  doubled_zero _

end PhysicalPnp.FoldedSAT.Pulse.Sturm
