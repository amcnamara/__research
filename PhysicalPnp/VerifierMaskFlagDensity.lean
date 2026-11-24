import PhysicalPnp.VerifierMaskSlotSuperposition
import PhysicalPnp.QuantumSearchMixedAdviceDensity

/-! The partial trace keeps the flag bit at the origin. Its environment contains
the alphabet component at the origin and every other cell. The environment
basis is represented by full configurations with the flag bit zeroed.
Distinct masks keep distinguishable environments after the clean computation. -/
namespace PhysicalPnp.VerifierMaskFlagDensity

open VerifierProjectionLine (origin)
open VerifierProjectionLine.Clean (State prepared)
open VerifierProjectionLine.Superposition (H Mask unitary state)
open VerifierMaskSlotSuperposition (coeff born)
open private record from PhysicalPnp.VerifierProjectionLineClean
open private label label_injective from PhysicalPnp.VerifierProjectionLineSuperposition
open private mode_at from PhysicalPnp.VerifierMaskSlotSuperposition
open scoped BigOperators ComplexConjugate ComplexOrder

attribute [local irreducible] BinarySATMembership.verifier VerifierProjectionLine.Superposition.unitary
attribute [local instance] VerifierProjectionLine.Superposition.instDecidableEqProdAlphabetBool
noncomputable section

/-- The part of a full basis label that is traced out. -/
abbrev Env (n : ℕ) := {s : State n // (s (origin n)).2=false}

local instance (n : ℕ) : DecidableEq (Env n) := Classical.decEq _

def setFlag (n : ℕ) (s : State n) (b : Bool) : State n :=
  Function.update s (origin n) ((s (origin n)).1,b)

@[simp] private theorem flag_at (n : ℕ) (s : State n) (b : Bool) :
    setFlag n s b (origin n)=((s (origin n)).1,b) := by simp [setFlag]

@[simp] private theorem flag_twice (n : ℕ) (s : State n) (a b : Bool) :
    setFlag n (setFlag n s a) b=setFlag n s b := by simp [setFlag,Function.update_idem]

@[simp] private theorem flag_restore (n : ℕ) (s : State n) :
    setFlag n s (s (origin n)).2=s := by simp [setFlag,Function.update_eq_self]

/-- Complete physical basis bijection. The environment retains the original
alphabet component of the origin as well as both components of all other cells. -/
def split (n : ℕ) : State n ≃ Env n × Bool where
  toFun s := (⟨setFlag n s false,by simp⟩,(s (origin n)).2)
  invFun p := setFlag n p.1.val p.2
  left_inv s := by simp
  right_inv p := by
    rcases p with ⟨⟨s,h⟩,b⟩
    apply Prod.ext
    · apply Subtype.ext
      change setFlag n (setFlag n s b) false=s
      rw [flag_twice,←h,flag_restore]
    · change (setFlag n s b (origin n)).2=b
      simp

/-- Matrix of the reduced pure-state density operator. Each summand uses the
same complete environment for the two different ket and bra flag indices. -/
def partialTrace (n : ℕ) (ψ : H n) : Matrix Bool Bool ℂ :=
  fun i j=>∑e : Env n,ψ ((split n).symm (e,i)) * conj (ψ ((split n).symm (e,j)))

private def hidden (x : Word) (m : Mask x.length) : Env x.length :=
  ⟨prepared x (List.ofFn m) false,rfl⟩

private theorem join_hidden (x : Word) (m : Mask x.length) (b : Bool) :
    (split x.length).symm (hidden x m,b)=prepared x (List.ofFn m) b := by
  change setFlag _ (prepared x (List.ofFn m) false) b=prepared x (List.ofFn m) b
  funext i
  by_cases eq : i=origin x.length
  · subst i
    rw [flag_at]
    rfl
  · have nz : i.val≠0 := fun h=>eq (Fin.ext h)
    simp [setFlag,Function.update_of_ne eq,prepared,record,nz]

private theorem hidden_inj (x : Word) : Function.Injective (hidden x) := by
  intro m k eq
  apply (label_injective x (fun _=>false))
  exact congrArg Subtype.val eq

def verdict (x : Word) (m : Mask x.length) : Bool := BinarySATVerifier.accepts x (List.ofFn m)

def evolved (x : Word) (a : Mask x.length→ℂ) : H x.length :=
  (unitary x.length : Module.End ℂ _) (state x a)

attribute [local irreducible] prepared split hidden VerifierProjectionLine.slots

private theorem component {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (f : I→A) (a : I→ℂ) (y : A) : (∑i,a i • QuantumSearchRegister.mode (f i)) y =
      ∑i,if f i=y then a i else 0 := by
  rw [QuantumSearchRegister.at_sum]
  exact Finset.sum_congr rfl (fun i _=>mode_at (f i) y (a i))

private theorem coordinate (x : Word) (a : Mask x.length→ℂ) (e : Env x.length) (b : Bool) :
    evolved x a ((split x.length).symm (e,b))=
      ∑m,if hidden x m=e ∧ verdict x m=b then a m else 0 := by
  rw [evolved,VerifierProjectionLine.Superposition.evolve,component]
  apply Finset.sum_congr rfl
  intro m _
  have agree : prepared x (List.ofFn m) (verdict x m)=(split x.length).symm (e,b) ↔
      hidden x m=e ∧ verdict x m=b := by
    rw [←join_hidden,(split x.length).symm.injective.eq_iff,Prod.mk.injEq]
  change (if prepared x (List.ofFn m) (verdict x m)=(split x.length).symm (e,b) then a m else 0)=_
  simp only [agree]

private theorem on_hidden (x : Word) (a : Mask x.length→ℂ) (m : Mask x.length) (b : Bool) :
    evolved x a ((split x.length).symm (hidden x m,b))=if verdict x m=b then a m else 0 := by
  rw [coordinate]
  calc
    _=∑k,if k=m then (if verdict x k=b then a k else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases eq : k=m <;> simp [eq,(hidden_inj x).eq_iff]
    _=_ := by simp

private theorem outside (x : Word) (a : Mask x.length→ℂ) (e : Env x.length) (b : Bool)
    (absent : ∀m, hidden x m≠e) : evolved x a ((split x.length).symm (e,b))=0 := by
  rw [coordinate]
  simp [absent]

def mass (x : Word) (a : Mask x.length→ℂ) (b : Bool) : ℝ :=
  ∑m,if verdict x m=b then ‖a m‖^2 else 0

/-- Complex phases and support of the initial mask amplitudes are arbitrary.
Every embedded mask has its own environment and just one flag value. -/
theorem trace_evolved (x : Word) (a : Mask x.length→ℂ) :
    partialTrace x.length (evolved x a)=Matrix.diagonal (fun b=>(mass x a b:ℂ)) := by
  classical
  ext i j
  let entry (e : Env x.length) := evolved x a ((split x.length).symm (e,i)) *
    conj (evolved x a ((split x.length).symm (e,j)))
  change (∑e,entry e)=_
  have keep : (∑e∈Finset.univ.image (hidden x),entry e)=∑e,entry e := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ missing
    have absent (m) : hidden x m≠e := fun eq=>missing (Finset.mem_image.mpr ⟨m,Finset.mem_univ _,eq⟩)
    simp only [entry,outside x a e i absent,zero_mul]
  rw [←keep,Finset.sum_image (fun _ _ _ _ eq=>hidden_inj x eq),Matrix.diagonal_apply]
  by_cases same : i=j
  · subst j
    rw [if_pos rfl,mass,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases bit : verdict x m=i <;> simp [entry,on_hidden,bit,Complex.mul_conj',Complex.ofReal_pow]
  · rw [if_neg same]
    apply Finset.sum_eq_zero
    intro m _
    by_cases bit : verdict x m=i
    · have other : verdict x m≠j := fun h=>same (bit.symm.trans h)
      simp [entry,on_hidden,other]
    · simp [entry,on_hidden,bit]

private theorem masses (x : Word) (a : Mask x.length→ℂ) :
    mass x a false+mass x a true=∑m,‖a m‖^2 := by
  rw [mass,mass,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  cases h : verdict x m <;> simp [h]

/-- The full, normalized slot state after the actual clean circuit is the
source for this physical one-qubit partial trace. -/
def matrix (x : Word) : Matrix Bool Bool ℂ :=
  partialTrace x.length ((unitary x.length : Module.End ℂ _) (VerifierMaskSlotSuperposition.input x))

theorem matrix_eq (x : Word) : matrix x=Matrix.diagonal (fun b : Bool=>
    if b then (born x:ℂ) else 1-(born x:ℂ)) := by
  have one : (∑m,‖coeff x m‖^2)=(1:ℝ) := by
    rw [←VerifierProjectionLine.Superposition.state_mass]
    change ‖VerifierMaskSlotSuperposition.input x‖^2=1
    rw [VerifierMaskSlotSuperposition.input_norm]
    norm_num
  have yes : mass x (coeff x) true=born x :=
    (VerifierProjectionLine.Superposition.born_amplitudes x (coeff x)).symm
  have no : mass x (coeff x) false=1-born x := by linarith [masses x (coeff x)]
  change partialTrace _ (evolved x (coeff x))=_
  rw [trace_evolved]
  apply congrArg Matrix.diagonal
  funext b
  cases b <;> simp [no,yes]

theorem matrix_positive (x : Word) : (matrix x).PosSemidef := by
  change (partialTrace _ (evolved x (coeff x))).PosSemidef
  rw [trace_evolved,Matrix.posSemidef_diagonal_iff]
  intro b
  apply Complex.nonneg_iff.mpr
  constructor
  · change 0≤mass x (coeff x) b
    apply Finset.sum_nonneg
    intro m _
    split <;> positivity
  · rfl

theorem trace_one (x : Word) : (matrix x).trace=1 := by
  rw [matrix_eq,Matrix.trace_diagonal,Fintype.sum_bool]
  simp

def density (x : Word) : QuantumSearchMixedAdvice.Density Bool :=
  ⟨matrix x,matrix_positive x,trace_one x⟩

end
end PhysicalPnp.VerifierMaskFlagDensity
