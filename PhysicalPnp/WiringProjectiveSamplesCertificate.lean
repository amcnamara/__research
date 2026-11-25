import PhysicalPnp.WiringProjectiveSamples
import PhysicalPnp.WiringContextualRing

/-! The contextual false file admits a commutative probability model for its
junction equations and for Boolean defects in expectation. Evaluating a
putative sum-of-squares identity in this model rules out a rational
degree-two refutation on these ring coordinates. -/
namespace PhysicalPnp.WiringProjective.Samples

open Moments
open SharingCircle (Order)
open WiringNinePhase (Affine)
open WiringGroundQuadraticTest (defect)

/-- An identity consisting of nonnegative slack, multiples of pointwise
junction equations, and constant multiples of Boolean defects cannot equal
minus one on all rational assignments. -/
theorem no_identity {n : ℕ} (e p : Order n) (P : Fin n→Mat)
    (proj : ∀i,IsProjection (P i)) (model : Affine Mat e p P)
    (slack : (Fin n→ℚ)→ℚ) (nonneg : ∀v,0≤slack v)
    (multiplier : Fin n→(Fin n→ℚ)→ℚ) (boolean : Fin n→ℚ) :
    ¬∀v : Fin n→ℚ, (-1:ℚ)=slack v
      +∑i,multiplier i v*(v i+v (e i)+v (p i)-1)
      +∑i,boolean i*defect (v i) := by
  intro identity
  let z (s : Sample) (i : Fin n) := value (P i) s
  have row_zero (s : Sample) (i : Fin n) :
      z s i+z s (e i)+z s (p i)-1=0 := by
    have eqn := congrFun (rows e p P model i) s
    exact sub_eq_zero.mpr eqn
  let correction (i : Fin n) : Values := boolean i • defect (value (P i))
  have correct (i : Fin n) : evaluator (correction i)=0 := by
    simp only [correction,map_smul,defect_zero (P i) (proj i),smul_zero]
  have relation : -(1:Values)=(fun s=>slack (z s))+∑i,correction i := by
    funext s
    have eqn:=identity (z s)
    simp only [row_zero,mul_zero,Finset.sum_const_zero,add_zero] at eqn
    simpa only [Pi.neg_apply,Pi.one_apply,Pi.add_apply,Finset.sum_apply,correction,
      Pi.smul_apply,smul_eq_mul,z,defect,Pi.mul_apply,Pi.sub_apply] using eqn
  have averaged:=congrArg evaluator relation
  simp only [map_neg,normalized,map_add,map_sum,correct,Finset.sum_const_zero,add_zero] at averaged
  have pos := positive (fun s=>slack (z s)) (fun s=>nonneg (z s))
  linarith

def affineForm {n : ℕ} (a : Option (Fin n)→ℚ) (v : Fin n→ℚ) : ℚ :=
  a none+∑i,a (some i)*v i

/-- The degrees are enforced by the supplied affine forms. The square
weights may be arbitrary nonnegative rationals. -/
theorem no_degree_two {n : ℕ} (e p : Order n) (P : Fin n→Mat)
    (proj : ∀i,IsProjection (P i)) (model : Affine Mat e p P)
    {h : ℕ} (squares : Fin h→Option (Fin n)→ℚ) (w : Fin h→ℚ) (positive_w : ∀j,0≤w j)
    (multipliers : Fin n→Option (Fin n)→ℚ) (boolean : Fin n→ℚ) :
    ¬∀v : Fin n→ℚ, (-1:ℚ)=(∑j,w j*(affineForm (squares j) v)^2)
      +∑i,affineForm (multipliers i) v*(v i+v (e i)+v (p i)-1)
      +∑i,boolean i*defect (v i) :=
  no_identity e p P proj model _ (fun _=>Finset.sum_nonneg
    (fun j _=>mul_nonneg (positive_w j) (sq_nonneg _))) _ _

end PhysicalPnp.WiringProjective.Samples

namespace PhysicalPnp.WiringContextual.Ring
open WiringProjective.Samples
open WiringGroundQuadraticTest (defect)

/-- Each sample sets every wire to an explicit rational value. -/
def sampleValue (i : Fin sites) : Values := value (values i)

theorem sample_rows : WiringNinePhase.Affine Values (SharingCircle.rot sites)
    (SingleRailSAT.program source) sampleValue := WiringProjective.Samples.rows _ _ _ models.2

theorem sample_defect (i : Fin sites) : evaluator (defect (sampleValue i))=0 :=
  defect_zero _ (models.1 i)

/-- The hypotheses on the commutative ring and evaluator are those in
`WiringGroundQuadraticTest.no_moments`, realized on a false file in the image
of the ordinary SAT compiler. -/
theorem commutative :
    ¬HistoryCNF.BinarySAT (SingleRailSAT.file source) ∧
    ∃(x : Fin sites→Values) (E : Values →+ ℚ),
      WiringNinePhase.Affine Values (SharingCircle.rot sites) (SingleRailSAT.program source) x ∧
      E 1=1 ∧ (∀u : Values,(∀s,0≤u s)→0≤E u) ∧ ∀i,E (defect (x i))=0 :=
  ⟨false_file,sampleValue,evaluator.toAddMonoidHom,sample_rows,WiringProjective.Samples.normalized,positive,sample_defect⟩

/-- Numerical wire labels in the parsed file have the same moment model,
including the equality gadgets on the two additional wires at every station. -/
theorem raw_samples : ∃(G : Std.Sat.CNF ℕ) (X : ℕ→Values),
    HistoryCNF.parse (SingleRailSAT.file source)=some G ∧ WiringNinePhase.Raw.Sums G X ∧
      ∀i,evaluator (defect (X i))=0 := by
  obtain ⟨P,G,parsed,eqs,proj⟩:=raw_projections
  refine ⟨G,fun i=>value (P i),parsed,?_,fun i=>defect_zero _ (proj i)⟩
  intro c hc proper
  have h:=congrArg channel (eqs c hc proper)
  simpa only [WiringNinePhase.Raw.rowSum,map_list_sum,List.map_map,Function.comp_def,
    channel,LinearMap.coe_mk,AddHom.coe_mk,value_one] using h

theorem no_degree_two_certificate {h : ℕ} (sq : Fin h→Option (Fin sites)→ℚ)
    (w : Fin h→ℚ) (hw : ∀j,0≤w j) (mul : Fin sites→Option (Fin sites)→ℚ)
    (c : Fin sites→ℚ) :
    ¬∀v : Fin sites→ℚ, (-1:ℚ)=(∑j,w j*(affineForm (sq j) v)^2)
      +∑i,affineForm (mul i) v*(v i+v (SharingCircle.rot sites i)+v (SingleRailSAT.program source i)-1)
      +∑i,c i*defect (v i) :=
  no_degree_two _ _ _ models.1 models.2 _ _ hw _ _

end PhysicalPnp.WiringContextual.Ring
