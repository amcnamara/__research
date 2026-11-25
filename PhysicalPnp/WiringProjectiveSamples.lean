import PhysicalPnp.WiringProjectiveMoments
import PhysicalPnp.WiringGroundQuadraticTest

/-! An explicit rational probability space realizes the full quadratic Gram table
of four by four rational matrices. Its 32 equiprobable samples obey every linear
junction equation exactly. A projector's Boolean defect has expectation zero. -/
namespace PhysicalPnp.WiringProjective.Samples
open Moments
abbrev Sample := Fin 4 × Fin 4 × Bool
abbrev Values := Sample→ℚ

theorem sample_count : Fintype.card Sample=32 := by decide

def avg (f : Values) : ℚ := (∑i : Fin 4,∑j : Fin 4,(f (i,j,true)+f (i,j,false)))/32

theorem uniform (f : Values) : avg f=(∑s : Sample,f s)/32 := by
  simp [avg,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]

theorem avg_add (f g : Values) : avg (f+g)=avg f+avg g := by
  simp only [avg,Pi.add_apply,←add_div]
  apply congrArg (fun z : ℚ=>z/32)
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem avg_scale (c : ℚ) (f : Values) : avg (c • f)=c*avg f := by
  simp only [avg,Pi.smul_apply,smul_eq_mul,←mul_add,←Finset.mul_sum]
  ring

def evaluator : Values →ₗ[ℚ] ℚ where
  toFun := avg
  map_add' := avg_add
  map_smul' c f := avg_scale c f

theorem normalized : evaluator 1=1 := by norm_num [evaluator,avg]

theorem positive (f : Values) (h : ∀s,0≤f s) : 0≤evaluator f :=
  div_nonneg (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>add_nonneg (h _) (h _)))) (by norm_num)

def mean (P : Mat) := dot 1 P
def center (P : Mat) := P-mean P • (1:Mat)

def value (P : Mat) (s : Sample) : ℚ :=
  mean P+(if s.2.2 then 2 else -2)*center P s.2.1 s.1

theorem value_add (P Q : Mat) : value (P+Q)=value P+value Q := by
  have mu : mean (P+Q)=mean P+mean Q := add_right ..
  have ce : center (P+Q)=center P+center Q := by
    unfold center
    rw [mu,add_smul]; abel
  funext s
  simp only [value,mu,ce,Matrix.add_apply,Pi.add_apply]
  ring

theorem value_one : value (1:Mat)=1 := by
  have m : mean 1=1 := unit_norm
  have zero : center 1=0 := by simp [center,m]
  funext s
  simp [value,m,zero]

private theorem scale_right (P Q : Mat) (c : ℚ) : dot P (c • Q)=c*dot P Q := by
  simp only [entry_sum,Matrix.smul_apply,smul_eq_mul,mul_left_comm _ c,←Finset.mul_sum]
  ring

theorem value_scale (r : ℚ) (P : Mat) : value (r • P)=r • value P := by
  have m : mean (r • P)=r*mean P := scale_right ..
  have c : center (r • P)=r • center P := by
    simp only [center,m,smul_sub,smul_smul]
  funext s
  simp only [value,m,c,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

def channel : Mat →ₗ[ℚ] Values where
  toFun := value
  map_add' := value_add
  map_smul' := value_scale

private theorem centered (P Q : Mat) : dot (center P) (center Q)=dot P Q-mean P*mean Q := by
  have subleft (a b c : Mat) : dot (a-b) c=dot a c-dot b c := by
    rw [symmetric _ c,sub_right,symmetric c a,symmetric c b]
  have sl (a b : Mat) (r : ℚ) : dot (r • a) b=r*dot a b := by
    rw [symmetric,scale_right,symmetric]
  rw [center,center,subleft,sub_right,sl,sub_right,scale_right,scale_right,unit_norm,symmetric P 1]
  unfold mean
  ring

private theorem flipped (a b c d : ℚ) : (a+2*b)*(c+2*d)+(a+(-2)*b)*(c+(-2)*d)=2*(a*c)+8*(b*d) := by ring

/-- The random correction is centered. Its scale and 16 entry coordinates recover
the Frobenius inner product divided by four on arbitrary matrices. -/
theorem realization (P Q : Mat) : evaluator (value P*value Q)=dot P Q := by
  change avg (value P*value Q)=_
  simp only [avg,Pi.mul_apply,value,if_true,Bool.false_eq_true,if_false,flipped,
    Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  have gram:=entry_sum (center P) (center Q)
  have shifted:=centered P Q
  linarith

theorem avg_value (P : Mat) : evaluator (value P)=mean P := by
  simpa only [value_one,one_mul] using realization 1 P

theorem defect_zero (P : Mat) (h : IsProjection P) :
    evaluator (WiringGroundQuadraticTest.defect (value P))=0 := by
  rw [WiringGroundQuadraticTest.defect,mul_sub,mul_one,map_sub,realization,avg_value,boolean_moment h]
  exact sub_self _

theorem rows {n : ℕ} (e p : SharingCircle.Order n) (P : Fin n→Mat)
    (h : WiringNinePhase.Affine Mat e p P) : WiringNinePhase.Affine Values e p (fun i=>value (P i)) := by
  intro i
  rw [←value_add,←value_add,h i,value_one]

end PhysicalPnp.WiringProjective.Samples
