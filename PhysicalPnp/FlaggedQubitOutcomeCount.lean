import PhysicalPnp.FlaggedQubitPOVM

/-! A common detector with at most three outputs loses at least 3/10 on a
hub or rim pair. The optimal four-outcome detector has smaller error. -/
namespace PhysicalPnp.FlaggedQubitOutcomeCount

open FlaggedQubit (Effect Plane UnitAxis)
open SignedCutQubitCommon (Measurement ratio contrast basis basis_unit contrast_basis)
open SignedCutQubitSpindle (axis target)
noncomputable section
variable {A : Type*} [Fintype A]

private theorem contrast_reserve (e : Effect) (f : Bool) (v : Plane) (unit : UnitAxis v) :
    contrast e v≤e.bias false+e.bias true+1-2*e.bias f := by
  have a := e.allowed false v unit
  have b := e.allowed true v unit
  have c := FlaggedQubit.opposite e false v unit
  have d := FlaggedQubit.opposite e true v unit
  cases f <;> unfold contrast <;> linarith

private def score (e : Effect) (a b : ℝ) := a*|contrast e (axis 1)|+b*|contrast e (axis 2)|

private theorem score_bound (e : Effect) (a b t : ℝ) (unit : a^2+b^2=1)
    (bound : ∀v,UnitAxis v → contrast e v≤t) : score e a b≤t := by
  let x := contrast e (axis 1)
  let y := contrast e (axis 2)
  let c := if 0≤x then a else -a
  let d := if 0≤y then b else -b
  have norm : c^2+d^2=1 := by dsimp [c,d]; split_ifs <;> simpa using unit
  have h := bound (basis c d) (basis_unit norm)
  rw [contrast_basis] at h
  change c*x+d*y≤t at h
  change a*|x|+b*|y|≤t
  by_cases hx : 0≤x <;> by_cases hy : 0≤y <;>
    simpa [c,d,hx,hy,abs_of_nonneg,abs_of_neg,lt_of_not_ge] using h

/-- A high-probability outcome on either hub consumes part of the available
contrast on the two perpendicular rim chords. -/
theorem hub_budget (M : Measurement A) (o : A) (f : Bool) (a b : ℝ) (unit : a^2+b^2=1) :
    a*ratio M 1+b*ratio M 2+(M.effect o).bias f≤3/2 := by
  classical
  let mass i := (M.effect i).bias false+(M.effect i).bias true
  have each (i : A) : score (M.effect i) a b ≤ mass i+(if i=o then 1-2*(M.effect o).bias f else 0) := by
    by_cases same : i=o
    · subst i
      rw [if_pos rfl]
      have bound := score_bound (M.effect o) a b _ unit (contrast_reserve (M.effect o) f)
      dsimp [mass]
      linarith only [bound]
    · rw [if_neg same,add_zero]
      exact score_bound (M.effect i) a b _ unit (SignedCutQubitCommon.contrast_le (M.effect i))
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  simp only [score,mass,Finset.sum_add_distrib,← Finset.mul_sum,M.mass,Finset.sum_ite_eq',Finset.mem_univ,if_true] at total
  unfold ratio
  linarith only [total]

private def eventGap (M : Measurement A) (S : Finset A) :=
  |(∑ i∈S,(M.effect i).bias false)-(∑ i∈S,(M.effect i).bias true)|

private theorem small_event (M : Measurement A) (S : Finset A) (small : S.card≤1) (a b : ℝ) (unit : a^2+b^2=1) :
    a*ratio M 1+b*ratio M 2+eventGap M S≤3/2 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl|⟨o,member⟩
  · have overall := SignedCutQubitCommon.tangent M a b unit
    simp [eventGap]
    linarith
  · have one : S={o} := by
      ext i
      exact ⟨fun h => Finset.mem_singleton.mpr ((Finset.card_le_one.mp small) i h o member),
        fun h => Finset.mem_singleton.mp h ▸ member⟩
    rw [one]
    simp only [eventGap,Finset.sum_singleton]
    have l := hub_budget M o false a b unit
    have r := hub_budget M o true a b unit
    have lpos := (FlaggedQubit.hub_band (M.effect o) false).1
    have rpos := (FlaggedQubit.hub_band (M.effect o) true).1
    change 0≤(M.effect o).bias false at lpos
    change 0≤(M.effect o).bias true at rpos
    by_cases side : (M.effect o).bias false≤(M.effect o).bias true
    · rw [abs_of_nonpos (sub_nonpos.mpr side)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge side))]
      linarith

/-- On at most three outputs, an event or its complement has at most one
member. The hub total variation can be measured on such a small event. -/
theorem tradeoff (M : Measurement A) (few : Fintype.card A≤3) (a b : ℝ) (unit : a^2+b^2=1) :
    a*ratio M 1+b*ratio M 2+SignedCutQubitCommon.tv M (.inr none)≤3/2 := by
  classical
  obtain ⟨S,exactTV⟩ := SignedCutQubitCommon.tv_event M (.inr none)
  change SignedCutQubitCommon.tv M (.inr none)=eventGap M S at exactTV
  rw [exactTV]
  have sizes := S.card_compl_add_card
  by_cases small : S.card≤1
  · exact small_event M S small a b unit
  have tail (f : Bool) : (∑ i∈Sᶜ,(M.effect i).bias f)=1-(∑ i∈S,(M.effect i).bias f) := by
    have both := Finset.sum_add_sum_compl S (fun i => (M.effect i).bias f)
    rw [M.mass] at both
    linarith
  have equal : eventGap M Sᶜ=eventGap M S := by
    simp only [eventGap,tail]
    rw [show (1-(∑ i∈S,(M.effect i).bias false))-(1-(∑ i∈S,(M.effect i).bias true))=
      (∑ i∈S,(M.effect i).bias true)-(∑ i∈S,(M.effect i).bias false) by ring,abs_sub_comm]
  rw [← equal]
  exact small_event M _ (by omega) a b unit

theorem three_loss (P : FlaggedQubitPOVM.POVM A) (few : Fintype.card A≤3) :
    (3/10 : ℝ)≤target (.inr none)-FlaggedQubitPOVM.tv P (.inr none) ∨
    (3/10 : ℝ)≤target (.inr (some 1))-FlaggedQubitPOVM.tv P (.inr (some 1)) ∨
    (3/10 : ℝ)≤target (.inr (some 2))-FlaggedQubitPOVM.tv P (.inr (some 2)) := by
  let M := FlaggedQubitPOVM.toAffine P
  have budget := tradeoff M few (4/5) (3/5) (by norm_num)
  simp only [FlaggedQubitPOVM.tv_eq,SignedCutQubitCommon.rim_tv]
  change 3/10≤1-SignedCutQubitCommon.tv M (.inr none) ∨ 3/10≤(8/5)/2-(8/5)/2*ratio M 1 ∨ 3/10≤(6/5)/2-(6/5)/2*ratio M 2
  by_contra! better
  linarith only [budget,better.1,better.2.1,better.2.2]

theorem four_necessary (P : FlaggedQubitPOVM.POVM A)
    (fits : ∀b,|target b-FlaggedQubitPOVM.tv P b|≤SignedCutQubitCommon.delta) : 4≤Fintype.card A := by
  by_contra! few
  have lt : SignedCutQubitCommon.delta<3/10 := by linarith [SignedCutQubitCommon.delta_range.2]
  have improve (b) := (le_abs_self (target b-FlaggedQubitPOVM.tv P b)).trans_lt ((fits b).trans_lt lt)
  rcases three_loss P (by omega) with h|h|h <;> exact (not_lt_of_ge h) (improve _)

/-- The minimum number of outcomes for a detector attaining the minimax error. -/
theorem outcome_minimum :
    (∀ {A : Type} [Fintype A] (P : FlaggedQubitPOVM.POVM A),
        (∀b,|target b-FlaggedQubitPOVM.tv P b|≤SignedCutQubitCommon.delta) → 4≤Fintype.card A) ∧
    ∃ P : FlaggedQubitPOVM.POVM (Bool × Bool),Fintype.card (Bool × Bool)=4 ∧
        ∀b,|target b-FlaggedQubitPOVM.tv P b|≤SignedCutQubitCommon.delta :=
  ⟨fun P => four_necessary P,FlaggedQubitPOVM.optimal,by decide,FlaggedQubitPOVM.optimal_error⟩

private theorem binary_tv (M : Measurement Bool) (b : SignedCutSpindle.Bond 3) :
    SignedCutQubitCommon.tv M b=SignedCutQubitSpindle.bias (M.effect false) b := by
  let l := (SignedCutSpindle.ising 3).left b
  let r := (SignedCutSpindle.ising 3).right b
  have rest (v) : SignedCutQubitCommon.law M v true=1-SignedCutQubitCommon.law M v false := by
    have norm := (SignedCutQubitCommon.normalized M v).2
    rw [Fintype.sum_bool] at norm
    linarith
  let x := SignedCutQubitCommon.law M l false
  let y := SignedCutQubitCommon.law M r false
  change (∑ o : Bool,|SignedCutQubitCommon.law M l o-SignedCutQubitCommon.law M r o|)/2=|x-y|
  rw [Fintype.sum_bool,rest l,rest r]
  have eq : (1-x)-(1-y)= -(x-y) := by ring
  change (|(1-x)-(1-y)|+|x-y|)/2=|x-y|
  rw [eq,abs_neg]
  ring

/-- One binary output shares a unit of total variation between the two hubs
and the antipodal rim preparations. Both pairs are individually orthogonal. -/
theorem binary_tradeoff (P : FlaggedQubitPOVM.POVM Bool) :
    FlaggedQubitPOVM.tv P (.inr none)+FlaggedQubitPOVM.tv P (.inr (some 0))≤1 := by
  simp only [FlaggedQubitPOVM.tv_eq,binary_tv]
  let e := (FlaggedQubitPOVM.toAffine P).effect false
  change |e.bias false-e.bias true|+
      |FlaggedQubit.rimValue e (1,0)-FlaggedQubit.rimValue e (-1,0)|≤1
  have diam : FlaggedQubit.rimValue e (1,0)-FlaggedQubit.rimValue e (-1,0)=(e.axis false).1-(e.axis true).1 := by
    simp [FlaggedQubit.rimValue,FlaggedQubit.dot]
    ring
  rw [diam]
  have a := contrast_reserve e false (1,0) (by norm_num [UnitAxis])
  have b := contrast_reserve e true (1,0) (by norm_num [UnitAxis])
  have c := contrast_reserve e false (-1,0) (by norm_num [UnitAxis])
  have d := contrast_reserve e true (-1,0) (by norm_num [UnitAxis])
  simp only [contrast,FlaggedQubit.dot,mul_one,mul_zero,mul_neg,add_zero] at a b c d
  rcases abs_cases (e.bias false-e.bias true) with ⟨x,_⟩|⟨x,_⟩ <;>
    rcases abs_cases ((e.axis false).1-(e.axis true).1) with ⟨y,_⟩|⟨y,_⟩ <;>
    rw [x,y] <;> linarith only [a,b,c,d]

private def complement (e : Effect) : Effect where
  bias f := 1-e.bias f
  axis f := -(e.axis f)
  allowed f q h := by
    have a := e.allowed f q h
    simp [FlaggedQubit.dot] at a ⊢
    constructor <;> linarith

private def binary (e : Effect) : Measurement Bool where
  effect o := if o then complement e else e
  mass f := by simp [Fintype.sum_bool,complement]
  zsum f := by simp [Fintype.sum_bool,complement]
  xsum f := by simp [Fintype.sum_bool,complement]

/-- The average of reading the flag and testing the signed Z polarization. -/
def halfEffect : Effect where
  bias f := if f then 1/4 else 3/4
  axis f := if f then (-1/4,0) else (1/4,0)
  allowed f q h := by
    have bound := abs_le.mp (FlaggedQubit.dot_bound (a:=(1,0)) (by norm_num [UnitAxis]) h)
    simp [FlaggedQubit.dot] at bound
    cases f <;> dsimp [FlaggedQubit.dot] <;> constructor <;> linarith

def binaryOptimal := FlaggedQubitPOVM.realize (binary halfEffect)

theorem binary_error (b : SignedCutSpindle.Bond 3) : |target b-FlaggedQubitPOVM.tv binaryOptimal b|≤1/2 := by
  simp only [binaryOptimal,FlaggedQubitPOVM.tv_eq,FlaggedQubitPOVM.roundtrip,binary_tv]
  change |target b-SignedCutQubitSpindle.bias halfEffect b|≤1/2
  rcases b with ⟨f,i⟩|(_|i)
  · cases f <;> fin_cases i <;> norm_num [target,SignedCutQubitSpindle.bias,SignedCutQubitSpindle.value,
      SignedCutSpindle.ising,SignedCutSpindle.network,halfEffect,FlaggedQubit.hubValue,FlaggedQubit.rimValue,
      FlaggedQubit.dot,SignedCutQubitSpindle.rim,Matrix.cons_val] <;>
      simp (disch := norm_num) [abs_of_nonneg,abs_of_nonpos] <;> norm_num
  · norm_num [target,SignedCutQubitSpindle.bias,SignedCutQubitSpindle.value,SignedCutSpindle.ising,
      SignedCutSpindle.network,halfEffect,FlaggedQubit.hubValue]
    simp (disch := norm_num) [abs_of_nonneg]
    norm_num
  · fin_cases i
    · change abs ((2:ℝ)/2-abs (FlaggedQubit.rimValue halfEffect (1,0)-FlaggedQubit.rimValue halfEffect (-1,0)))≤1/2
      norm_num [FlaggedQubit.rimValue,halfEffect,FlaggedQubit.dot]
      simp (disch := norm_num) [abs_of_nonneg]
      norm_num
    · change abs ((8/5:ℝ)/2-abs (FlaggedQubit.rimValue halfEffect (-1,0)-FlaggedQubit.rimValue halfEffect (7/25,24/25)))≤1/2
      norm_num [FlaggedQubit.rimValue,halfEffect,FlaggedQubit.dot]
      simp (disch := norm_num) [abs_of_nonneg,abs_of_nonpos]
      norm_num
    · change abs ((6/5:ℝ)/2-abs (FlaggedQubit.rimValue halfEffect (7/25,24/25)-FlaggedQubit.rimValue halfEffect (1,0)))≤1/2
      norm_num [FlaggedQubit.rimValue,halfEffect,FlaggedQubit.dot]
      simp (disch := norm_num) [abs_of_nonneg,abs_of_nonpos]
      norm_num

theorem binary_feasible_iff (eps : ℝ) :
    (∃ P : FlaggedQubitPOVM.POVM Bool,∀b,|target b-FlaggedQubitPOVM.tv P b|≤eps) ↔ 1/2≤eps := by
  constructor
  · rintro ⟨P,fits⟩
    have a := (le_abs_self _).trans (fits (.inr none))
    have b := (le_abs_self _).trans (fits (.inr (some 0)))
    change 1-FlaggedQubitPOVM.tv P (.inr none)≤eps at a
    rw [show target (.inr (some 0))=(1:ℝ) by norm_num [target,SignedCutQubitSpindle.length,Matrix.cons_val]] at b
    linarith only [a,b,binary_tradeoff P]
  · exact fun h => ⟨binaryOptimal,fun b => (binary_error b).trans h⟩

end
end PhysicalPnp.FlaggedQubitOutcomeCount
