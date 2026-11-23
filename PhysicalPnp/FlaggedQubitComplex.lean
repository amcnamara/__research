import PhysicalPnp.FlaggedQubit
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Complex four-dimensional effects on a flag and a qubit, restricted
to the flag-diagonal states with real qubit density matrices. -/
namespace PhysicalPnp.FlaggedQubitComplex

open FlaggedQubit (Plane UnitAxis dot)
open scoped ComplexOrder Matrix
noncomputable section

abbrev Basis := Bool × Fin 2
abbrev Operator := Matrix Basis Basis ℂ
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

structure Measurement where
  op : Operator
  positive : op.PosSemidef
  complement : (1-op).PosSemidef

def block (A : Operator) (f : Bool) : Two := A.submatrix (fun i => (f,i)) (fun i => (f,i))
def bias (A : Two) := ((A 0 0).re+(A 1 1).re)/2
def axis (A : Two) : Plane := (((A 0 0).re-(A 1 1).re)/2,((A 0 1).re+(A 1 0).re)/2)
def form (A : Two) (a b : ℝ) := (A 0 0).re*a^2+((A 0 1).re+(A 1 0).re)*a*b+(A 1 1).re*b^2

private theorem real_form (A : Two) (a b : ℝ) :
    (dotProduct (star ![(a:ℂ),(b:ℂ)]) (A *ᵥ ![(a:ℂ),(b:ℂ)])).re=form A a b := by
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,form]
  ring

private theorem form_nonneg {A : Two} (pos : A.PosSemidef) (a b : ℝ) : 0≤form A a b := by
  rw [← real_form]
  exact pos.re_dotProduct_nonneg _

private theorem form_axis (A : Two) (a b : ℝ) :
    form A a b=(a^2+b^2)*bias A+dot (axis A) (a^2-b^2,2*a*b) := by
  unfold form bias axis dot
  dsimp only
  ring

private theorem complement_form (A : Operator) (f : Bool) (a b : ℝ) :
    form (block (1-A) f) a b=a^2+b^2-form (block A f) a b := by
  simp [form,block,Matrix.submatrix,Matrix.one_apply]
  ring

/-- Every point of the real Bloch circle is a pure real qubit. -/
theorem amplitudes (q : Plane) (unit : UnitAxis q) :
    ∃ a b : ℝ,a^2+b^2=1 ∧ a^2-b^2=q.1 ∧ 2*a*b=q.2 := by
  change q.1^2+q.2^2=1 at unit
  by_cases south : q.1= -1
  · exact ⟨0,1,by norm_num,by rw [south]; norm_num,by nlinarith⟩
  let a := Real.sqrt ((1+q.1)/2)
  have lower := (abs_le.mp ((sq_le_one_iff_abs_le_one q.1).mp (by nlinarith [sq_nonneg q.2]))).1
  have range : 0<(1+q.1)/2 := by linarith [lt_of_le_of_ne lower (Ne.symm south)]
  have apos : 0<a := Real.sqrt_pos.mpr range
  have asq : a^2=(1+q.1)/2 := Real.sq_sqrt range.le
  let b := q.2/(2*a)
  have bsq : b^2=(1-q.1)/2 := by
    change (q.2/(2*a))^2=_
    rw [div_pow,div_eq_iff (by positivity : (2*a)^2≠0),mul_pow,asq]
    nlinarith
  refine ⟨a,b,by linarith,by linarith,?_⟩
  change 2*a*(q.2/(2*a))=q.2
  field_simp

def toAffine (E : Measurement) : FlaggedQubit.Effect where
  bias f := bias (block E.op f)
  axis f := axis (block E.op f)
  allowed f q unit := by
    obtain ⟨a,b,mass,z,x⟩ := amplitudes q unit
    have value := form_axis (block E.op f) a b
    rw [mass,z,x,one_mul] at value
    have lo := form_nonneg (E.positive.submatrix (fun i => (f,i))) a b
    have hi := form_nonneg (E.complement.submatrix (fun i => (f,i))) a b
    change 0≤form (block E.op f) a b at lo
    change 0≤form (block (1-E.op) f) a b at hi
    rw [complement_form,mass,value] at hi
    exact ⟨value ▸ lo,by linarith⟩

def qubit (q : Plane) (i j : Fin 2) : ℂ :=
  if i=j then if i=0 then (((1+q.1)/2 : ℝ):ℂ) else (((1-q.1)/2 : ℝ):ℂ) else ((q.2/2 : ℝ):ℂ)

def atFlag (f : Bool) (q : Plane) : Operator := fun i j =>
  if i.1=f ∧ j.1=f then qubit q i.2 j.2 else 0

def hub (f : Bool) := atFlag f (0,0)
def rim (q : Plane) : Operator := ((2:ℂ)⁻¹) • (atFlag false q+atFlag true (-q))
def born (A state : Operator) := (A*state).trace.re

theorem born_flag (A : Operator) (f : Bool) (q : Plane) :
    born A (atFlag f q)=bias (block A f)+dot (axis (block A f)) q := by
  cases f <;>
    simp [born,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,
      atFlag,qubit,bias,axis,block,dot,Complex.mul_re] <;> ring

theorem born_hub (E : Measurement) (f : Bool) :
    born E.op (hub f)=FlaggedQubit.hubValue (toAffine E) f := by
  rw [hub,born_flag]
  simp [toAffine,FlaggedQubit.hubValue,dot]

theorem born_rim (E : Measurement) (q : Plane) :
    born E.op (rim q)=FlaggedQubit.rimValue (toAffine E) q := by
  have split : born E.op (rim q)=(born E.op (atFlag false q)+born E.op (atFlag true (-q)))/2 := by
    simp [born,rim,Matrix.mul_smul,Matrix.mul_add,Complex.mul_re]
    ring
  rw [split,born_flag,born_flag]
  simp [FlaggedQubit.rimValue,toAffine,FlaggedQubit.dot_neg,sub_eq_add_neg,add_assoc]

def realBlock (c : ℝ) (u : Plane) (i j : Fin 2) : ℂ :=
  if i=j then if i=0 then ((c+u.1:ℝ):ℂ) else ((c-u.1:ℝ):ℂ) else (u.2:ℂ)

def diagonalBlocks (A : Bool→Two) : Operator := fun i j => if i.1=j.1 then A i.1 i.2 j.2 else 0

private def quadratic (c : ℝ) (u : Plane) (a b : ℝ) :=
  c*(a^2+b^2)+u.1*(a^2-b^2)+u.2*(2*a*b)

private theorem quadratic_nonneg (c : ℝ) (u : Plane) (allowed : ∀q,UnitAxis q → 0≤c+dot u q)
    (a b : ℝ) : 0≤quadratic c u a b := by
  let t := a^2+b^2
  by_cases zero : t=0
  · change a^2+b^2=0 at zero
    have aa : a=0 := by nlinarith [sq_nonneg b]
    have bb : b=0 := by nlinarith [sq_nonneg a]
    simp [quadratic,aa,bb]
  let q : Plane := ((a^2-b^2)/t,(2*a*b)/t)
  have unit : UnitAxis q := by
    change ((a^2-b^2)/t)^2+((2*a*b)/t)^2=1
    field_simp
    dsimp [t]
    ring
  have mass : 0≤t := by dsimp [t]; positivity
  calc
    0≤t*(c+dot u q) := mul_nonneg mass (allowed q unit)
    _=quadratic c u a b := by
      dsimp [dot,q,quadratic]
      field_simp
      dsimp [t]
      ring

private theorem realBlock_positive (c : ℝ) (u : Plane) (allowed : ∀q,UnitAxis q → 0≤c+dot u q) :
    Matrix.PosSemidef (realBlock c u) := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [realBlock]
  · intro v
    have lo := quadratic_nonneg c u allowed (v 0).re (v 1).re
    have hi := quadratic_nonneg c u allowed (v 0).im (v 1).im
    apply Complex.nonneg_iff.mpr
    simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two,realBlock,Complex.mul_re,Complex.mul_im,Complex.star_def]
    constructor
    · unfold quadratic at lo hi
      linarith only [lo,hi]
    · ring

private theorem blocks_positive (A : Bool→Two) (pos : ∀f,(A f).PosSemidef) :
    (diagonalBlocks A).PosSemidef := by
  constructor
  · apply Matrix.IsHermitian.ext
    rintro ⟨f,i⟩ ⟨g,j⟩
    by_cases eq : f=g
    · subst g
      simpa [diagonalBlocks] using (pos f).isHermitian.apply i j
    · simp [diagonalBlocks,eq,Ne.symm eq]
  · intro v
    have split : dotProduct (star v) (diagonalBlocks A *ᵥ v)=
        ∑ f : Bool,dotProduct (star (fun i => v (f,i))) (A f *ᵥ fun i => v (f,i)) := by
      simp [dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fintype.sum_bool,diagonalBlocks]
    rw [split]
    exact Finset.sum_nonneg fun f _ => (pos f).2 _

def realize (e : FlaggedQubit.Effect) : Measurement where
  op := diagonalBlocks (fun f => realBlock (e.bias f) (e.axis f))
  positive := blocks_positive _ (fun f => realBlock_positive _ _ (fun q h => (e.allowed f q h).1))
  complement := by
    have eq : (1 : Operator)-diagonalBlocks (fun f => realBlock (e.bias f) (e.axis f))=
        diagonalBlocks (fun f => realBlock (1-e.bias f) (-(e.axis f))) := by
      ext ⟨f,i⟩ ⟨g,j⟩
      by_cases same : f=g
      · subst g
        fin_cases i <;> fin_cases j <;> simp [diagonalBlocks,realBlock,Matrix.one_apply] <;> ring
      · simp [diagonalBlocks,Matrix.one_apply,same]
    rw [eq]
    apply blocks_positive
    intro f
    apply realBlock_positive
    intro q unit
    have upper := (e.allowed f q unit).2
    simp [dot] at upper ⊢
    linarith

/-- Every affine effect on the real circle has a complex POVM realization. -/
theorem roundtrip (e : FlaggedQubit.Effect) : toAffine (realize e)=e := by
  have center : (toAffine (realize e)).bias=e.bias := by
    ext f
    simp [toAffine,realize,bias,block,diagonalBlocks,realBlock]
  have direction : (toAffine (realize e)).axis=e.axis := by
    funext f
    apply Prod.ext <;> simp [toAffine,realize,axis,block,diagonalBlocks,realBlock]
  exact FlaggedQubit.Effect.mk.injEq .. |>.mpr ⟨center,direction⟩

private theorem flag_blocks (f : Bool) (q : Plane) : atFlag f q=
    diagonalBlocks (fun g => if g=f then realBlock (1/2) (q.1/2,q.2/2) else 0) := by
  ext ⟨g,i⟩ ⟨h,j⟩
  by_cases same : g=h
  · subst h
    by_cases active : g=f
    · subst g
      fin_cases i <;> fin_cases j <;> simp [atFlag,diagonalBlocks,qubit,realBlock] <;> ring
    · simp [atFlag,diagonalBlocks,active]
  · have empty : ¬(g=f ∧ h=f) := fun eq => same (eq.1.trans eq.2.symm)
    simp [atFlag,diagonalBlocks,same,empty]

private theorem flag_positive (f : Bool) (q : Plane) (lo : ∀r,UnitAxis r → -1≤dot q r) :
    (atFlag f q).PosSemidef := by
  rw [flag_blocks]
  apply blocks_positive
  intro g
  split
  · apply realBlock_positive
    intro r unit
    have bound := lo r unit
    dsimp [dot] at bound ⊢
    linarith
  · exact Matrix.PosSemidef.zero

private theorem flag_trace (f : Bool) (q : Plane) : (atFlag f q).trace=1 := by
  cases f <;> simp [atFlag,qubit,Matrix.trace,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two] <;> ring

private theorem half_positive {A : Operator} (pos : A.PosSemidef) : (((2:ℂ)⁻¹) • A).PosSemidef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [pos.isHermitian.apply]
  · intro x
    rw [Matrix.smul_mulVec_assoc,dotProduct_smul]
    change 0≤(2:ℂ)⁻¹ * _
    exact mul_nonneg (Complex.nonneg_iff.mpr (by norm_num)) (pos.2 x)

def IsDensity (A : Operator) := A.PosSemidef ∧ A.trace=1

theorem hub_density (f : Bool) : IsDensity (hub f) := by
  exact ⟨flag_positive f (0,0) (by simp [dot]),flag_trace _ _⟩

theorem rim_density (q : Plane) (unit : UnitAxis q) : IsDensity (rim q) := by
  have pos (g : Bool) (r : Plane) (pure : UnitAxis r) := flag_positive g r (fun a h => (abs_le.mp (FlaggedQubit.dot_bound pure h)).1)
  refine ⟨half_positive ((pos false q unit).add (pos true (-q) (FlaggedQubit.negate_unit unit))),?_⟩
  norm_num [rim,Matrix.trace_smul,Matrix.trace_add,flag_trace]

/-- For the physical states the Born trace itself is real. -/
theorem trace_eq_born (E : Measurement) (state : Operator) (density : IsDensity state) :
    (E.op*state).trace=((born E.op state : ℝ):ℂ) := by
  have real : star (E.op*state).trace=(E.op*state).trace := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,density.1.isHermitian.eq,E.positive.isHermitian.eq,Matrix.trace_mul_comm]
  apply Complex.ext
  · rfl
  · have same := congrArg Complex.im real
    simp [Complex.star_def] at same
    change (E.op*state).trace.im=0
    linarith

theorem trace_hub (E : Measurement) (f : Bool) :
    (E.op*hub f).trace=((FlaggedQubit.hubValue (toAffine E) f : ℝ):ℂ) :=
  (trace_eq_born E _ (hub_density f)).trans (congrArg Complex.ofReal (born_hub E f))

theorem trace_rim (E : Measurement) (q : Plane) (unit : UnitAxis q) :
    (E.op*rim q).trace=((FlaggedQubit.rimValue (toAffine E) q : ℝ):ℂ) :=
  (trace_eq_born E _ (rim_density q unit)).trans (congrArg Complex.ofReal (born_rim E q))

abbrev Circle := {q : Plane // UnitAxis q}
def quantumProfile (E : Measurement) := (fun f => born E.op (hub f),fun q : Circle => born E.op (rim q.val))
def affineProfile (e : FlaggedQubit.Effect) := (FlaggedQubit.hubValue e,fun q : Circle => FlaggedQubit.rimValue e q.val)

/-- The same measurement must supply all hub and rim values at once. -/
theorem profiles : Set.range quantumProfile=Set.range affineProfile := by
  have profile (E : Measurement) : quantumProfile E=affineProfile (toAffine E) :=
    Prod.ext (funext (born_hub E)) (funext (fun q => born_rim E q.val))
  ext p
  constructor
  · rintro ⟨E,rfl⟩
    exact ⟨toAffine E,(profile E).symm⟩
  · rintro ⟨e,rfl⟩
    exact ⟨realize e,by rw [profile,roundtrip]⟩

private theorem blocks_mul (A B : Bool→Two) :
    diagonalBlocks A*diagonalBlocks B=diagonalBlocks (fun f => A f*B f) := by
  ext ⟨f,i⟩ ⟨g,j⟩
  cases f <;> cases g <;> simp [Matrix.mul_apply,diagonalBlocks,Fintype.sum_prod_type,Fintype.sum_bool]

def Projective (E : Measurement) := E.op*E.op=E.op

theorem flag_projective : Projective (realize FlaggedQubit.flagTest) := by
  simp only [Projective,realize,blocks_mul]
  apply congrArg diagonalBlocks
  funext f i j
  cases f <;> fin_cases i <;> fin_cases j <;> simp [FlaggedQubit.flagTest,realBlock,Matrix.mul_apply,Fin.sum_univ_two]

theorem polar_projective (q : Plane) (unit : UnitAxis q) : Projective (realize (FlaggedQubit.polarTest q unit)) := by
  simp only [Projective,realize,blocks_mul]
  apply congrArg diagonalBlocks
  funext f i j
  have norm : q.1^2+q.2^2=1 := unit
  cases f <;> fin_cases i <;> fin_cases j <;>
    simp [FlaggedQubit.polarTest,realBlock,Matrix.mul_apply,Fin.sum_univ_two,Complex.ext_iff,Complex.mul_re,Complex.mul_im] <;>
    nlinarith only [norm]

end
end PhysicalPnp.FlaggedQubitComplex
