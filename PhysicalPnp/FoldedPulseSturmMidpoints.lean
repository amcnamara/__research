import PhysicalPnp.FoldedPulseSturmBlocks
import PhysicalPnp.FoldedPulseIntegral

/-! At one center per width-4⁻ⁿ cell, each model produces one sampled 1
and all remaining samples are 0. The shifted tridiagonal has separated
positive and negative pivots, so its integer Sturm count is the model count. -/
namespace PhysicalPnp.FoldedSAT.Pulse.Sturm

open RobustWitness (Formula)
open QuarterPulse (Assignment child liveCount pulse)

noncomputable def point (n i : ℕ) : ℝ := (2*(i:ℝ)+1)/(2*4^n)

/-- The two outer quarters contain the child grids. The reflected right
quarter is visited in the opposite order. The middle two quarters are dark. -/
def hit : (n : ℕ) → (Assignment n→Bool) → ℕ → Bool
  | 0,live,_=>live Fin.elim0
  | n+1,live,i=>
    if i<4^n then hit n (child live false) i
    else if 3*4^n≤ i then hit n (child live true) (4^(n+1)-1-i)
    else false

theorem sample_hit (n : ℕ) (live : Assignment n→Bool) {i : ℕ} (inside : i<4^n) :
    pulse n live (point n i)=((hit n live i).toNat : ℝ) := by
  induction n generalizing i with
  | zero =>
    have zero : i=0 := by simpa using inside
    subst i
    cases h : live Fin.elim0 <;> norm_num [hit,point,QuarterPulse.zero_eq,QuarterPulse.tent,h]
  | succ n ih =>
    let c:=4^n
    have cpos : 0<c:=by dsimp [c];positivity
    have rcpos : 0<(c:ℝ):=by exact_mod_cast cpos
    have clen : 4^(n+1)=4*c:=by simp [c,pow_succ,Nat.mul_comm]
    have pos : 0<(8:ℝ)*c:=by positivity
    have now : point (n+1) i=(2*(i:ℝ)+1)/(8*c) := by
      unfold point
      simp only [c,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
      ring
    have childPt (j : ℕ) : point n j=(2*(j:ℝ)+1)/(2*c):=by simp [point,c]
    by_cases lo : i<c
    · have stay : (i:ℝ)+1≤c:=by exact_mod_cast lo
      have branch : point (n+1) i≤1/4:=by rw [now];apply (div_le_iff₀ pos).mpr;linarith
      have scaleEq : 4*point (n+1) i=point n i:=by rw [now,childPt];ring
      rw [QuarterPulse.left n live branch,scaleEq,ih _ lo]
      simp [hit,show i<4^n from lo]
    by_cases hi : 3*c≤ i
    · have bound : 3*(c:ℝ)≤ i:=by exact_mod_cast hi
      have branch : 3/4≤point (n+1) i:=by rw [now];apply (le_div_iff₀ pos).mpr;linarith
      let j:=4^(n+1)-1-i
      have ji : j+i+1=4*c:=by dsimp [j];omega
      have jr : (j:ℝ)+i+1=4*c:=by exact_mod_cast ji
      have shrink : j<c:=by omega
      have scaleEq : 4*(1-point (n+1) i)=point n j:=by
        rw [now,childPt]
        field_simp
        linear_combination -16*(c:ℝ)*jr
      rw [QuarterPulse.right n live branch,scaleEq,ih _ shrink]
      simp [hit,show ¬i<4^n from lo,show 3*4^n ≤ i from hi,j]
    · have below : (i:ℝ)+1≤3*c:=by exact_mod_cast (show i+1≤3*c by omega)
      have above : (c:ℝ)≤ i:=by exact_mod_cast (Nat.le_of_not_gt lo)
      have a : 1/4≤point (n+1) i:=by rw [now];apply (le_div_iff₀ pos).mpr;linarith
      have b : point (n+1) i≤3/4:=by rw [now];apply (div_le_iff₀ pos).mpr;linarith
      rw [QuarterPulse.gap n live a b]
      simp [hit,show ¬i<4^n from lo,show ¬3*4^n ≤ i from hi]

theorem hit_count (n : ℕ) (live : Assignment n→Bool) :
    ∑ i∈Finset.range (4^n), (hit n live i).toNat=liveCount n live := by
  induction n with
  | zero =>
    rw [QuarterPulse.liveCount_zero]
    cases h : live Fin.elim0 <;> simp [hit,h]
  | succ n ih =>
    let c:=4^n
    have clen : 4^(n+1)=4*c:=by simp [c,pow_succ,Nat.mul_comm]
    let f (i:ℕ):=(hit (n+1) live i).toNat
    have left (j:ℕ) (hj:j<c) : f j=(hit n (child live false) j).toNat:=by simp [f,hit,show j<4^n from hj]
    have dark (j:ℕ) (hj:j<2*c) : f (c+j)=0:=by
      have lo : ¬c+j<4^n:=by change ¬c+j<c;omega
      have hi : ¬3*4^n≤c+j:=by change ¬3*c≤c+j;omega
      simp [f,hit,lo,hi]
    have right (j:ℕ) (hj:j<c) : f (3*c+j)=(hit n (child live true) (c-1-j)).toNat:=by
      have lo : ¬3*c+j<4^n:=by change ¬3*c+j<c;omega
      have hi : 3*4^n≤3*c+j:=by change 3*c≤3*c+j;omega
      have idx : 4^(n+1)-1-(3*c+j)=c-1-j:=by omega
      simp [f,hit,lo,hi,idx]
    have partition : 4^(n+1)=(c+2*c)+c:=by omega
    change ∑ i∈Finset.range (4^(n+1)), f i=_
    rw [partition,Finset.sum_range_add,Finset.sum_range_add,QuarterPulse.liveCount_succ]
    have lsum : ∑ j∈Finset.range c, f j=liveCount n (child live false) :=
      (Finset.sum_congr rfl (fun j hj=>left j (Finset.mem_range.mp hj))).trans (ih _)
    have msum : ∑ j∈Finset.range (2*c), f (c+j)=0 := Finset.sum_eq_zero (fun j hj=>dark j (Finset.mem_range.mp hj))
    have rsum : ∑ j∈Finset.range c, f (3*c+j)=liveCount n (child live true) :=
      (Finset.sum_congr rfl (fun j hj=>right j (Finset.mem_range.mp hj))).trans
        ((Finset.sum_range_reflect (fun j=>(hit n (child live true) j).toNat) c).trans (ih _))
    rw [lsum,msum,show c+2*c=3*c by omega,rsum,add_zero]

/-- The exact integer sample equals the Boolean pulse times its common denominator. -/
theorem peak_numerator (F : Formula n) (i : ℕ) (inside : i<4^n) :
    (Integer.report F (2*(4:ℤ)^n) (2*(i:ℤ)+1)).value =
      ((hit n (F.eval ·) i).toNat:ℤ)*(4*4^n) := by
  let d:=2*(4:ℤ)^n
  let a:=2*(i:ℤ)+1
  have dpos : 0<d:=by dsimp [d];positivity
  have lower : 0< (2:ℝ)*4^n:=by positivity
  have index : (i:ℝ)+1≤4^n:=by exact_mod_cast inside
  have good : point n i∈Set.Icc 0 1:=
    ⟨by unfold point;positivity,by unfold point;apply (div_le_iff₀ lower).mpr;linarith⟩
  have pdef : (Evaluator.Fixed.ratio d a:ℝ)=point n i:=by simp [Evaluator.Fixed.ratio,point,d,a]
  have v:=Integer.exact_value (K:=ℝ) F dpos a
  rw [pdef,eq_tree F ⟨_, good⟩,sample_hit n _ inside] at v
  change ((Integer.report F d a).value:ℝ)/((2*d:ℤ):ℝ)=_ at v
  have dnon : ((2*d:ℤ):ℝ)≠0:=by exact_mod_cast (show 2*d≠0 by omega)
  have h:=(div_eq_iff dnon).mp v
  change (Integer.report F d a).value=_
  have den : 2*d=4*(4:ℤ)^n := by dsimp [d];ring
  rw [den] at h
  exact_mod_cast h

theorem midpoint_diagonal (F : Formula n) (i : ℕ) (inside : i<4^n) :
    diagonal F (4^n) i=((degree (4^n) i:ℤ) +
        if hit n (F.eval ·) i then -64 else 64)*bond (4^n) := by
  have p:=peak_numerator F i inside
  simp only [diagonal,Nat.cast_pow,Nat.cast_ofNat]
  rw [p]
  have power : (16:ℤ)^n=(4^n:ℤ)^2:=by rw [pow_two,←mul_pow];norm_num
  cases h:hit n (F.eval ·) i <;> simp [divisor,power,bond] <;> ring

private theorem separated_count (e : ℚ) (positive : 0<e) (rows : List ℤ) (shift : ℚ)
    (low : -e≤shift) (high : shift≤e)
    (sep : ∀a∈rows, (a:ℚ)≤ -(3*e) ∨ 3*e≤(a:ℚ)) :
    blockCount e rows shift=(rows.map fun a=> (decide (a<0)).toNat).sum := by
  induction rows generalizing shift with
  | nil => simp [blockCount]
  | cons a rows ih =>
    let p:=(a:ℚ)-shift
    have tail := fun b (hb : b∈rows)=>sep b (List.mem_cons_of_mem a hb)
    rcases sep a List.mem_cons_self with neg|pos
    · have pneg : p<0:=by dsimp [p];linarith
      have sep' : e≤ -p:=by dsimp [p];linarith
      have lo : -e≤e^2/p := (le_div_iff_of_neg pneg).mpr (by nlinarith only [mul_le_mul_of_nonneg_left sep' positive.le])
      have hi : e^2/p≤e := (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) pneg.le).trans positive.le
      have aneg : a<0 := by
        have z:(a:ℚ)<0:=by linarith
        exact_mod_cast z
      rw [blockCount.eq_def]
      simp only [p,ne_of_lt pneg,if_false,pneg,aneg,decide_true,Bool.toNat_true,
        List.map_cons,List.sum_cons,ih (e^2/p) lo hi tail]
    · have ppos : 0<p:=by dsimp [p];linarith
      have sep' : e≤p:=by dsimp [p];linarith
      have hi : e^2/p≤e := (div_le_iff₀ ppos).mpr (by nlinarith only [mul_le_mul_of_nonneg_left sep' positive.le])
      have lo : -e≤e^2/p := (neg_nonpos.mpr positive.le).trans (div_nonneg (sq_nonneg _) ppos.le)
      have anon : ¬a<0 := by
        have z:(0:ℚ)≤a:=by linarith
        exact not_lt.mpr (by exact_mod_cast z)
      rw [blockCount.eq_def]
      simp only [p,ne_of_gt ppos,if_false,not_lt.mpr ppos.le,anon,decide_false,Bool.toNat_false,
        List.map_cons,List.sum_cons,ih (e^2/p) lo hi tail]

private theorem degree_le (J i : ℕ) : degree J i≤2 := by
  unfold degree
  cases decide (0 < i) <;> cases decide (i+1<J) <;> decide

/-- One sample per chamber recovers the model count for every parsed formula. -/
theorem midpoints_exact (F : Formula n) : (report F (4^n)).changes=models F := by
  let J:=4^n
  let e:=bond J
  have positive : 0<e:=by dsimp [e,bond,J];positivity
  have rpositive : (0:ℚ)<e:=by exact_mod_cast positive
  let a:=diagonal F J
  let b:=hit n (F.eval ·)
  have values (i:ℕ) (inside:i<J) :
      (b i=true → a i≤ -(3*e)) ∧ (b i=false → 3*e≤a i) := by
    have d : (degree J i:ℤ)≤2:=by exact_mod_cast degree_le J i
    have nn : 0≤(degree J i:ℤ):=by positivity
    have expression : a i=((degree J i:ℤ)+ if b i then -64 else 64)*e :=
      midpoint_diagonal F i inside
    constructor
    · intro hit'
      rw [expression,hit'];simp only [if_true]
      nlinarith only [mul_le_mul_of_nonneg_right d positive.le,positive]
    · intro missed
      rw [expression,missed];simp
      nlinarith only [mul_nonneg nn positive.le,positive]
  have sep : ∀q∈(List.range J).map a, (q:ℚ)≤ -(3*(e:ℚ)) ∨ 3*(e:ℚ)≤q := by
    intro q hq
    obtain ⟨i,mem,rfl⟩:=List.mem_map.mp hq
    obtain ⟨yes,no⟩:=values i (List.mem_range.mp mem)
    cases val:b i
    · right;exact_mod_cast no val
    · left;exact_mod_cast yes val
  have agreement (i:ℕ) (inside:i<J) : (decide (a i<0)).toNat=(b i).toNat := by
    obtain ⟨yes,no⟩:=values i inside
    cases val:b i
    · have z:=no val
      simp [show ¬a i<0 by omega]
    · have z:=yes val
      simp [show a i<0 by omega]
  change (report F J).changes=_
  rw [report_rows,sturm_eq_blocks _ positive.ne',separated_count (e:ℚ) rpositive _
    0 (by linarith) rpositive.le sep]
  have rr : (List.range J).toFinset=Finset.range J:=by ext i;simp
  rw [List.map_map,←List.sum_toFinset _ List.nodup_range,rr]
  change ∑ i∈Finset.range J, (decide (a i<0)).toNat=_
  rw [Finset.sum_congr rfl (fun i hi=>agreement i (Finset.mem_range.mp hi))]
  exact (hit_count n (F.eval ·)).trans (QuarterPulse.liveCount_eq_card n _)

theorem raw_midpoints_exact (w : Word) :
    (raw w (4^(RobustWitness.load w).names)).changes=models (RobustWitness.load w).source :=
  midpoints_exact _

theorem raw_midpoints_positive (w : Word) :
    0<(raw w (4^(RobustWitness.load w).names)).changes ↔ HistoryCNF.BinarySAT w := by
  rw [raw_midpoints_exact,models_pos]
  exact RobustWitness.load_sat w

/-- Pulse-circuit gate count for the actual J site evaluations. The integer
determinant arithmetic and the initial name packing are additional costs. -/
def pulseGateWork (F : Formula n) (J : ℕ) : ℕ :=
  ∑ i∈Finset.range J, (Integer.report F (2*(J:ℤ)) (2*(i:ℤ)+1)).work

theorem pulseGateWork_exact (F : Formula n) (J : ℕ) :
    pulseGateWork F J=J*(12+26*n+3*F.length+3*RobustWitness.literals F) := by
  simp [pulseGateWork,Integer.work]

end PhysicalPnp.FoldedSAT.Pulse.Sturm
