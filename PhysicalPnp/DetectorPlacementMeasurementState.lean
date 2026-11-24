import PhysicalPnp.TourSwitchLaneQuantum

/-! A classical emitter chooses one entry of a nonempty list uniformly and
prepares the corresponding computational basis state on all binary sites.
After tracing out uninstalled sites, an arbitrary effect acts on the full
joint Hilbert space of the installed sensors. List multiplicities are physical
frequencies. -/

namespace PhysicalPnp.DetectorPlacementMeasurement

open Matrix
open scoped BigOperators Matrix ComplexOrder
open QuantumSearchMixedAdvice (Density)
open FixedSearchFingerprint (Effect mixedProbability)
open TourSwitchLaneQuantum (basisState detector basis_read)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Observation (S : Finset I) := ↥S → Bool
abbrev Environment (S : Finset I) := {i : I // i ∉ S} → Bool

def configuration (p : Finset I) (i : I) : Bool := decide (i ∈ p)

def observe (S p : Finset I) (i : ↥S) : Bool := configuration p i.val

def dark (S : Finset I) : Observation S := fun _ => false

def missed (ps : List (Finset I)) (S : Finset I) : ℕ :=
  (ps.filter (fun p => Disjoint p S)).length

omit [Fintype I] in
theorem observed_dark (S p : Finset I) : observe S p = dark S ↔ Disjoint p S := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i present installed
    have entry := congrFun h ⟨i,installed⟩
    simp [observe,configuration,dark,present] at entry
  · intro apart
    funext i
    have absent : i.val ∉ p := fun h => apart h i.property
    simp [observe,configuration,dark,absent]

omit [Fintype I] in
theorem missed_zero_iff (ps : List (Finset I)) (S : Finset I) :
    missed ps S = 0 ↔ ∀ p ∈ ps, (p ∩ S).Nonempty := by
  simp [missed,List.filter_eq_nil_iff,Finset.disjoint_iff_inter_eq_empty,
    Finset.nonempty_iff_ne_empty]

/-- A full computational basis index specifies exactly one configuration
in the unobserved environment and one on the installed sensors. -/
def split (S : Finset I) : (I → Bool) ≃ Environment S × Observation S where
  toFun x := (fun i => x i.val, fun i => x i.val)
  invFun t i := if h : i ∈ S then t.2 ⟨i,h⟩ else t.1 ⟨i,h⟩
  left_inv x := by funext i; by_cases h : i ∈ S <;> simp [h]
  right_inv t := by
    apply Prod.ext
    · funext i; simp [i.property]
    · funext i; simp [i.property]

noncomputable section

/-- Trace out every uninstalled site in the physical computational basis. -/
def partialTrace (S : Finset I) (ρ : Matrix (I → Bool) (I → Bool) ℂ) :
    Matrix (Observation S) (Observation S) ℂ :=
  fun u v => ∑ h : Environment S, ρ ((split S).symm (h,u)) ((split S).symm (h,v))

theorem partial_basis (S : Finset I) (x : I → Bool) :
    partialTrace S (basisState x).op = (basisState ((split S x).2)).op := by
  ext u v
  change (∑ h : Environment S, (basisState x).op ((split S).symm (h,u))
    ((split S).symm (h,v))) = _
  by_cases same : u=v
  · subst v
    simp only [basisState,Matrix.diagonal_apply_eq]
    have point (h : Environment S) :
        (split S).symm (h,u)=x ↔ h=(split S x).1 ∧ u=(split S x).2 := by
      rw [Equiv.symm_apply_eq]
      exact Prod.ext_iff
    simp only [point]
    by_cases hit : u=(split S x).2 <;> simp [hit]
  · rw [show (basisState ((split S x).2)).op u v=0 from Matrix.diagonal_apply_ne _ same]
    apply Finset.sum_eq_zero
    intro h _
    apply Matrix.diagonal_apply_ne
    exact fun eq => same (congrArg Prod.snd ((split S).symm.injective eq))

private theorem partial_add (S : Finset I) (A B : Matrix (I→Bool) (I→Bool) ℂ) :
    partialTrace S (A+B) = partialTrace S A + partialTrace S B := by
  ext; simp only [partialTrace,Matrix.add_apply,Finset.sum_add_distrib]

private theorem partial_smul (S : Finset I) (z : ℂ) (A : Matrix (I→Bool) (I→Bool) ℂ) :
    partialTrace S (z • A) = z • partialTrace S A := by
  ext; simp only [partialTrace,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

/-- Unnormalized sum of the emitted basis projectors. -/
def histogram (xs : List J) : Matrix J J ℂ := (xs.map (fun j => (basisState j).op)).sum

theorem histogram_diagonal (xs : List J) :
    histogram xs = Matrix.diagonal (fun j => (xs.count j : ℂ)) := by
  induction xs with
  | nil => simp [histogram]
  | cons a xs ih =>
    rw [histogram,List.map_cons,List.sum_cons,←histogram,ih]
    change Matrix.diagonal _ + Matrix.diagonal _ = _
    rw [Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext j
    by_cases same : j=a
    · subst a; simp [List.count_cons,add_comm]
    · simp [List.count_cons,same,Ne.symm same]

theorem histogram_trace (xs : List J) : (histogram xs).trace=(xs.length : ℂ) := by
  induction xs with
  | nil => simp [histogram]
  | cons a xs ih =>
    rw [histogram,List.map_cons,List.sum_cons,←histogram,Matrix.trace_add,(basisState a).trace_one,ih]
    simp [add_comm]

/-- The normalized mixture on a nonempty list. For the empty list this
matrix is defined as zero, permitting total functions in the numerical API. -/
def mixture (xs : List J) : Matrix J J ℂ :=
  (((xs.length : ℝ)⁻¹ : ℝ) : ℂ) • histogram xs

theorem mixture_positive (xs : List J) : (mixture xs).PosSemidef := by
  rw [mixture,histogram_diagonal,←Matrix.diagonal_smul]
  apply Matrix.PosSemidef.diagonal
  intro j
  change 0 ≤ (((xs.length : ℝ)⁻¹ : ℝ) : ℂ) * (xs.count j : ℂ)
  exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) (Nat.cast_nonneg _)

theorem mixture_trace (xs : List J) (nonempty : xs ≠ []) : (mixture xs).trace = 1 := by
  have hn : xs.length ≠ 0 := fun h => nonempty (List.length_eq_zero_iff.mp h)
  rw [mixture,Matrix.trace_smul,histogram_trace,smul_eq_mul]
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast hn)

def multiState (xs : List J) (nonempty : xs ≠ []) : Density J :=
  ⟨mixture xs,mixture_positive xs,mixture_trace xs nonempty⟩

private theorem partial_histogram (S : Finset I) (xs : List (I→Bool)) :
    partialTrace S (histogram xs) = histogram (xs.map (fun x => (split S x).2)) := by
  induction xs with
  | nil => ext; simp [histogram,partialTrace]
  | cons x xs ih =>
    change partialTrace S ((basisState x).op + histogram xs) =
      (basisState ((split S x).2)).op + histogram (xs.map (fun y => (split S y).2))
    rw [partial_add,partial_basis,ih]

theorem partial_mixture (S : Finset I) (xs : List (I→Bool)) :
    partialTrace S (mixture xs) = mixture (xs.map (fun x => (split S x).2)) := by
  simp only [mixture,partial_smul,partial_histogram,List.length_map]

/-- The actual reduced matrix of the uniform source after the uninstalled
sites are traced out. -/
def reduced (ps : List (Finset I)) (S : Finset I) :=
  partialTrace S (mixture (ps.map configuration))

theorem reduced_eq (ps : List (Finset I)) (S : Finset I) :
    reduced ps S = mixture (ps.map (observe S)) := by
  simp only [reduced,partial_mixture,List.map_map]
  rfl

theorem reduced_diagonal (ps : List (Finset I)) (S : Finset I) :
    reduced ps S = Matrix.diagonal
      (fun u => (((ps.map (observe S)).count u : ℂ) / (ps.length : ℂ))) := by
  rw [reduced_eq,mixture,histogram_diagonal,←Matrix.diagonal_smul]
  apply congrArg Matrix.diagonal
  funext u
  simp [div_eq_inv_mul]

omit [Fintype I] in
theorem dark_count (ps : List (Finset I)) (S : Finset I) :
    (ps.map (observe S)).count (dark S) = missed ps S := by
  induction ps with
  | nil => simp [missed]
  | cons p ps ih =>
    by_cases apart : Disjoint p S
    · have hit := (observed_dark S p).mpr apart
      simp [List.count_cons,hit,ih,missed,apart]
    · have hit := mt (observed_dark S p).mp apart
      simp [List.count_cons,hit,Ne.symm hit,ih,missed,apart]

theorem dark_entry (ps : List (Finset I)) (S : Finset I) :
    reduced ps S (dark S) (dark S) = (missed ps S : ℂ) / ps.length := by
  rw [reduced_diagonal,Matrix.diagonal_apply_eq,dark_count]

/-- Measuring no excitation on the full device leaves the pure dark state. -/
theorem partial_reference (S : Finset I) :
    partialTrace S (basisState (fun _ : I => false)).op = (basisState (dark S)).op :=
  partial_basis S _

def installedState (ps : List (Finset I)) (S : Finset I) (nonempty : ps ≠ []) :
    Density (Observation S) where
  op := reduced ps S
  positive := reduced_eq ps S ▸ mixture_positive _
  trace_one := reduced_eq ps S ▸ mixture_trace _ (by simpa using nonempty)

end
end PhysicalPnp.DetectorPlacementMeasurement
