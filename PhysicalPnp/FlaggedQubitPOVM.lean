import PhysicalPnp.FlaggedQubitComplex
import PhysicalPnp.SignedCutQubitBasis

/-! A normalized complex measurement on the joint flag and qubit. The
outcome operators may have arbitrary coherences. Their complete classical
response profiles on the specified preparations have an affine description. -/
namespace PhysicalPnp.FlaggedQubitPOVM

open FlaggedQubitComplex (Basis Operator)
open SignedCutSpindle (Vertex Bond ising)
open scoped ComplexOrder
noncomputable section

structure POVM (A : Type*) [Fintype A] where
  op : A→Operator
  positive : ∀o,(op o).PosSemidef
  complete : ∑ o,op o=1

variable {A : Type*} [Fintype A]

private theorem sum_positive (P : POVM A) (s : Finset A) : (∑ o∈s,P.op o).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0:Operator).PosSemidef)
  | insert o s h ih => rw [Finset.sum_insert h]; exact (P.positive o).add ih

/-- For an individual outcome the complementary effect is the sum of the
remaining positive outcome operators, including the empty sum. -/
def outcome (P : POVM A) (o : A) : FlaggedQubitComplex.Measurement where
  op := P.op o
  positive := P.positive o
  complement := by
    classical
    have eq := (Finset.univ.sum_erase_add P.op (Finset.mem_univ o)).trans P.complete
    rw [← eq_sub_iff_add_eq.mpr eq]
    exact sum_positive P _

private theorem entry_sum (P : POVM A) (i j : Basis) :
    (∑ o,(P.op o i j).re)=((1:Operator) i j).re := by
  simpa only [Matrix.sum_apply,Complex.re_sum] using congrArg (fun B : Operator => (B i j).re) P.complete

def toAffine (P : POVM A) : SignedCutQubitCommon.Measurement A where
  effect o := FlaggedQubitComplex.toAffine (outcome P o)
  mass f := by
    change (∑ o,((P.op o (f,0) (f,0)).re+(P.op o (f,1) (f,1)).re)/2)=1
    rw [← Finset.sum_div,Finset.sum_add_distrib,entry_sum,entry_sum]
    norm_num [Matrix.one_apply]
  zsum f := by
    change (∑ o,((P.op o (f,0) (f,0)).re-(P.op o (f,1) (f,1)).re)/2)=0
    rw [← Finset.sum_div,Finset.sum_sub_distrib,entry_sum,entry_sum]
    simp [Matrix.one_apply]
  xsum f := by
    change (∑ o,((P.op o (f,0) (f,1)).re+(P.op o (f,1) (f,0)).re)/2)=0
    rw [← Finset.sum_div,Finset.sum_add_distrib,entry_sum,entry_sum]
    simp [Matrix.one_apply]

/-- Realizing every outcome on the same flag basis produces a POVM. -/
def realize (M : SignedCutQubitCommon.Measurement A) : POVM A where
  op o := (FlaggedQubitComplex.realize (M.effect o)).op
  positive o := (FlaggedQubitComplex.realize (M.effect o)).positive
  complete := by
    ext ⟨f,i⟩ ⟨g,j⟩ : 1
    rw [Matrix.sum_apply]
    have mass : (∑ o,((M.effect o).bias f:ℂ))=1 := by exact_mod_cast M.mass f
    have zsum : (∑ o,(((M.effect o).axis f).1:ℂ))=0 := by exact_mod_cast M.zsum f
    have xsum : (∑ o,(((M.effect o).axis f).2:ℂ))=0 := by exact_mod_cast M.xsum f
    by_cases equal : f=g
    · subst g
      fin_cases i <;> fin_cases j <;>
        simp [FlaggedQubitComplex.realize,FlaggedQubitComplex.diagonalBlocks,FlaggedQubitComplex.realBlock,Matrix.one_apply,
          Finset.sum_add_distrib,Finset.sum_sub_distrib,mass,zsum,xsum]
    · simp [FlaggedQubitComplex.realize,FlaggedQubitComplex.diagonalBlocks,Matrix.one_apply,equal]

theorem roundtrip (M : SignedCutQubitCommon.Measurement A) : toAffine (realize M)=M := by
  have eq : (toAffine (realize M)).effect=M.effect := funext (fun o => FlaggedQubitComplex.roundtrip (M.effect o))
  exact SignedCutQubitCommon.Measurement.mk.injEq .. |>.mpr eq

def quantumProfile (P : POVM A) := fun o => FlaggedQubitComplex.quantumProfile (outcome P o)
def affineProfile (M : SignedCutQubitCommon.Measurement A) := fun o => FlaggedQubitComplex.affineProfile (M.effect o)

theorem profile (P : POVM A) : quantumProfile P=affineProfile (toAffine P) := by
  funext o
  exact Prod.ext (funext (FlaggedQubitComplex.born_hub (outcome P o)))
    (funext (fun q => FlaggedQubitComplex.born_rim (outcome P o) q.val))

/-- One normalized measurement supplies all entries for all outcomes and
all hub and rim preparations, including every direction of the real circle. -/
theorem profiles (A : Type*) [Fintype A] : Set.range (@quantumProfile A _)=Set.range (@affineProfile A _) := by
  ext p
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨toAffine P,(profile P).symm⟩
  · rintro ⟨M,rfl⟩
    exact ⟨realize M,by rw [profile,roundtrip]⟩

def preparation : Vertex 3→Operator := Sum.elim FlaggedQubitComplex.hub (fun i => FlaggedQubitComplex.rim (SignedCutQubitSpindle.rim i))

theorem density (v : Vertex 3) : FlaggedQubitComplex.IsDensity (preparation v) := by
  rcases v with f|i
  · exact FlaggedQubitComplex.hub_density f
  · exact FlaggedQubitComplex.rim_density _ (SignedCutQubitSpindle.rim_unit i)

def law (P : POVM A) (v : Vertex 3) (o : A) := FlaggedQubitComplex.born (P.op o) (preparation v)

theorem law_eq (P : POVM A) (v : Vertex 3) (o : A) : law P v o=SignedCutQubitCommon.law (toAffine P) v o := by
  rcases v with f|i
  · exact FlaggedQubitComplex.born_hub (outcome P o) f
  · exact FlaggedQubitComplex.born_rim (outcome P o) _

theorem trace_law (P : POVM A) (v : Vertex 3) (o : A) :
    (P.op o*preparation v).trace=((law P v o:ℝ):ℂ) :=
  FlaggedQubitComplex.trace_eq_born (outcome P o) _ (density v)

theorem normalized (P : POVM A) (v : Vertex 3) : (∀o,0≤law P v o) ∧ ∑ o,law P v o=1 := by
  simpa only [law_eq] using SignedCutQubitCommon.normalized (toAffine P) v

def tv (P : POVM A) (b : Bond 3) :=
  (∑ o,|law P ((ising 3).left b) o-law P ((ising 3).right b) o|)/2

theorem tv_eq (P : POVM A) (b : Bond 3) : tv P b=SignedCutQubitCommon.tv (toAffine P) b := by
  simp only [tv,law_eq,SignedCutQubitCommon.tv,SignedCutQubitCommon.law,SignedCutQubitSpindle.bias]

theorem shared_loss (P : POVM A) :
    SignedCutQubitCommon.delta ≤ SignedCutQubitSpindle.target (.inr (some 1))-tv P (.inr (some 1)) ∨
    SignedCutQubitCommon.delta ≤ SignedCutQubitSpindle.target (.inr (some 2))-tv P (.inr (some 2)) := by
  simpa only [tv_eq] using SignedCutQubitCommon.shared_loss (toAffine P)

theorem tv_upper (P : POVM A) (b : Bond 3) : tv P b≤SignedCutQubitSpindle.target b := by
  rw [tv_eq]
  exact SignedCutQubitCommon.tv_upper _ _

theorem independently_attained (b : Bond 3) :
    ∃ P : POVM (Bool × Bool),tv P b=SignedCutQubitSpindle.target b := by
  obtain ⟨M,best⟩ := SignedCutQubitCommon.independently_attained b
  exact ⟨realize M,by rw [tv_eq,roundtrip,best]⟩

def optimal : POVM (Bool × Bool) := realize SignedCutQubitCommon.optimal

theorem optimal_tv (b : Bond 3) : tv optimal b=SignedCutQubitCommon.tv SignedCutQubitCommon.optimal b := by
  rw [optimal,tv_eq,roundtrip]

theorem optimal_error (b : Bond 3) : |SignedCutQubitSpindle.target b-tv optimal b|≤SignedCutQubitCommon.delta := by
  rw [optimal_tv]
  exact SignedCutQubitCommon.optimal_error b

theorem critical_pairs : (SignedCutQubitSpindle.target (.inr (some 1))-tv optimal (.inr (some 1))=SignedCutQubitCommon.delta) ∧
    (SignedCutQubitSpindle.target (.inr (some 2))-tv optimal (.inr (some 2))=SignedCutQubitCommon.delta) := by
  simp only [optimal_tv]
  exact ⟨SignedCutQubitCommon.optimal_one,SignedCutQubitCommon.optimal_two⟩

/-- The lower and upper thresholds coincide across all finite-outcome POVMs. -/
theorem feasible_iff (eps : ℝ) :
    (∃ n : ℕ,∃ P : POVM (Fin n),∀ b,|SignedCutQubitSpindle.target b-tv P b|≤eps) ↔
      SignedCutQubitCommon.delta≤eps := by
  rw [← SignedCutQubitCommon.feasible_iff]
  constructor
  · rintro ⟨n,P,fits⟩
    exact ⟨n,toAffine P,by simpa only [tv_eq] using fits⟩
  · rintro ⟨n,M,fits⟩
    exact ⟨n,realize M,by simpa only [tv_eq,roundtrip] using fits⟩

end
end PhysicalPnp.FlaggedQubitPOVM
