import PhysicalPnp.TourSwitchCutParity
import PhysicalPnp.TourSwitchParseCount
import PhysicalPnp.TourSwitchRawBranch
import Mathlib.Algebra.MvPolynomial.Eval

/-! A separate indeterminate records the choice on each orbit of the
directory switch. Every legal successor permutation therefore has its own
squarefree monomial, including when an even number of tours exist. -/
namespace PhysicalPnp.TourSwitchWeights

open TourSwitchParse (Board Directory Perm Matrix Represents)
open TourSwitchRawBranch (Hamiltonian)
open MvPolynomial (monomial coeff)

variable {B : Board n}

def successor (D : Directory B) (use : D.Root→Bool) : Perm n := B.base*D.action use

theorem successor_apply (D : Directory B) (use : D.Root→Bool) (i : Fin n) :
    successor D use i=B.base (if use (D.atRoot i) then B.switch i else i) := rfl

/-- A switch appears at power one when its outgoing edges are toggled. -/
def exponent {ι : Type*} [Fintype ι] (use : ι→Bool) : ι →₀ ℕ where
  support := Finset.univ.filter (fun i=>use i)
  toFun i := if use i then 1 else 0
  mem_support_toFun i := by cases h : use i <;> simp [h]

@[simp] theorem exponent_apply {ι : Type*} [Fintype ι] (use : ι→Bool) (i : ι) :
    exponent use i=if use i then 1 else 0 := rfl

theorem exponent_injective (ι : Type*) [Fintype ι] :
    Function.Injective (exponent (ι:=ι)) := by
  intro u v eq
  funext i
  have same := congrArg (fun e : ι →₀ ℕ => e i) eq
  simp only [exponent_apply] at same
  cases a : u i <;> cases b : v i <;> simp_all

def flag (p : Perm n) : ZMod 2 :=
  if (TourSwitchMerge.check (TourSwitchMerge.initial p)).value then 1 else 0

open Classical in
theorem flag_eq (p : Perm n) : flag p=if p.IsCycleOn Set.univ then 1 else 0 := by
  simp only [flag,TourSwitchMerge.check_spec _ p (TourSwitchMerge.initial_stores p)]

noncomputable def polynomial (D : Directory B) : MvPolynomial D.Root (ZMod 2) :=
  ∑ use : D.Root→Bool, monomial (exponent use) (flag (successor D use))

theorem coefficient_flag (D : Directory B) (use : D.Root→Bool) :
    coeff (exponent use) (polynomial D)=flag (successor D use) := by
  classical
  simp only [polynomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,
    (exponent_injective D.Root).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]

open Classical in
theorem coefficient (D : Directory B) (use : D.Root→Bool) :
    coeff (exponent use) (polynomial D)=if (successor D use).IsCycleOn Set.univ then 1 else 0 := by
  rw [coefficient_flag,flag_eq]

theorem cover_iff (D : Directory B) {A : Matrix n} (spec : Represents B A) :
    Hamiltonian A ↔ ∃ use : D.Root→Bool, (successor D use).IsCycleOn Set.univ := by
  constructor
  · rintro ⟨p,edges,tour⟩
    let v : {q : Perm n // TourSwitchParse.Cover A q} := ⟨p,edges⟩
    refine ⟨D.coverEquiv spec v,?_⟩
    have back : successor D (D.coverEquiv spec v)=p :=
      congrArg Subtype.val ((D.coverEquiv spec).symm_apply_apply v)
    rwa [back]
  · rintro ⟨use,tour⟩
    exact ⟨_,((D.coverEquiv spec).symm use).property,tour⟩

theorem nonzero_iff (D : Directory B) {A : Matrix n} (spec : Represents B A) :
    polynomial D≠0 ↔ Hamiltonian A := by
  classical
  rw [cover_iff D spec]
  constructor
  · intro live
    by_contra! none
    apply live
    simp [polynomial,flag_eq,none]
  · rintro ⟨use,cycle⟩ zero
    have marked := coefficient D use
    rw [zero,MvPolynomial.coeff_zero,if_pos cycle] at marked
    exact zero_ne_one marked

theorem parsed_nonzero (bits : Word) {B : Board n} (parsed : TourSwitchParse.parse n bits=some B) :
    polynomial B.directory≠0 ↔ Hamiltonian (TourSwitchParse.matrix n bits) :=
  nonzero_iff B.directory (TourSwitchParse.parse_spec n bits B parsed)

/-- The ordinary word parser supplies the directory and rejects malformed
or irregular boards. Its existential tour decision is formal nonzeroness. -/
theorem raw_iff (bits : Word) : (TourSwitchRawBranch.solve bits).isSome=true ↔
    ∃ B : Board (TourSwitchWord.side bits.length), TourSwitchWord.decode bits=some B ∧ polynomial B.directory≠0 := by
  rw [TourSwitchRawBranch.solve_isSome]
  change ((TourSwitchWord.decode bits).bind TourSwitchRawBranch.boardSearch).isSome=true ↔ _
  cases h : TourSwitchWord.decode bits with
  | none => simp
  | some B =>
    simp only [Option.bind_some,Option.some.injEq,exists_eq_left']
    exact (TourSwitchRawBranch.board_complete _ _ (TourSwitchParse.parse_spec _ bits B h)).trans
      (parsed_nonzero bits h).symm

end PhysicalPnp.TourSwitchWeights
