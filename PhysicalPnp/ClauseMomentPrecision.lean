import PhysicalPnp.ClauseSpectralThermal
import PhysicalPnp.SpectralUnitLower

/-! A matched ordinary yes/no pair with identical variable incidences.
Normalized moments of every order can receive the same bounded-error answers.
Both truth values are directly available from the clauses. -/

namespace PhysicalPnp.ClauseMomentPrecision

open LocalReferenceSpin (Formula)
open EqualityChainCut (violations)
open SpectralUnitLower (units badCount)

def cap (n : ℕ) (sign : Bool) : Std.Sat.CNF.Clause (Fin n) := List.ofFn fun i => (i,sign)
def formula (n : ℕ) (sign : Bool) : Formula n := cap n sign :: units n
def flat (n : ℕ) (bit : Bool) : Fin n → Bool := fun _ => bit

theorem same_addresses (n : ℕ) : (formula n true).map (List.map Prod.fst) =
    (formula n false).map (List.map Prod.fst) := by simp [formula,cap,List.map_ofFn,Function.comp_def]

theorem cap_false (n : ℕ) (sign : Bool) (x : Fin n → Bool) :
    (cap n sign).eval x=false ↔ x=flat n (!sign) := by
  simp only [cap,Std.Sat.CNF.Clause.eval,List.any_eq_false,List.mem_ofFn,forall_exists_index,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    funext i
    have one := h (i,sign) i rfl
    cases e : x i <;> cases sign <;> simp_all [flat]
  · rintro rfl
    simp [flat]

theorem energy (n : ℕ) (s : Bool) (x : Fin n → Bool) :
    violations (formula n s) x = badCount n x + (if x=flat n (!s) then 1 else 0) := by
  rw [←SpectralUnitLower.violations_units]
  split_ifs with h
  · have e := (cap_false n s x).mpr h
    simp [violations,formula,List.filter_cons,e]
  · have e := Bool.eq_true_of_not_eq_false (fun l => h ((cap_false n s x).mp l))
    simp [violations,formula,List.filter_cons,e]

theorem flat_count (n : ℕ) (s : Bool) : badCount n (flat n s) = if s then 0 else n := by
  unfold badCount flat
  rw [List.ofFn_const]
  cases s <;> simp [List.count_replicate]

theorem decisions (n : ℕ) (positive : 0<n) :
    (formula n true).eval (flat n true)=true ∧ ∀ x,(formula n false).eval x=false := by
  constructor
  · apply (EqualityChainCut.zero_violations ..).mp
    have diff : flat n true ≠ flat n false := fun h =>
      Bool.noConfusion (congrFun h ⟨0,positive⟩)
    simp [energy,flat_count,diff]
  · intro x
    apply Bool.eq_false_iff.mpr
    intro sat
    have empty := (EqualityChainCut.zero_violations ..).mpr sat
    rw [energy] at empty
    by_cases h : x=flat n true
    · simp [h,flat_count] at empty
    · have pos : badCount n x ≠ 0 := by
        intro z
        apply h
        have nn := List.count_eq_zero.mp z
        funext i
        by_contra ne
        apply nn
        exact List.mem_ofFn.mpr ⟨i,by cases e : x i <;> simp_all [flat]⟩
      simp [h,pos] at empty

def total (F : Formula n) (f : ℕ → ℚ) := ∑ x : Fin n → Bool, f (violations F x)
def mean (F : Formula n) (f : ℕ → ℚ) := total F f / (2:ℚ)^n

private theorem correction (n : ℕ) (s : Bool) (f : ℕ → ℚ) :
    total (formula n s) f = total (units n) f +
      (f (badCount n (flat n (!s))+1)-f (badCount n (flat n (!s)))) := by
  let v := flat n (!s)
  have each (x : Fin n → Bool) : f (violations (formula n s) x) =
      f (violations (units n) x) + if x=v then f (badCount n v+1)-f (badCount n v) else 0 := by
    rw [energy,SpectralUnitLower.violations_units]
    by_cases h : x=v <;> simp [h,v] at *
  simp only [total,each,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,v]

theorem difference (n : ℕ) (f : ℕ → ℚ) :
    mean (formula n true) f - mean (formula n false) f =
      (f 0 - f 1 + f (n+1) - f n)/(2:ℚ)^n := by
  rw [mean,mean,correction,correction,←sub_div]
  simp [flat_count]
  ring

/-- Infinite-temperature proposal followed by the finite-temperature weight. -/
theorem warm (n : ℕ) (z : ℚ) :
    mean (formula n true) (z^·) - mean (formula n false) (z^·) =
      (1-z)*(1-z^n)/(2:ℚ)^n := by rw [difference]; simp only [pow_zero,pow_one,pow_succ]; ring

theorem monotone_bound (n : ℕ) (f : ℕ → ℚ)
    (mon : Monotone f) (low : 0 ≤ f 0) (high : f (n+1) ≤ 1) :
    |mean (formula n true) f - mean (formula n false) f| ≤ 1/(2:ℚ)^n := by
  rw [difference,abs_div,abs_of_pos (by positivity : 0 < (2:ℚ)^n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  have a := mon (show 0≤1 by omega)
  have b := mon (show n≤n+1 by omega)
  have c := mon (show 1≤n+1 by omega)
  have d := mon (show 0≤n by omega)
  constructor <;> linarith

def scaled (n k u : ℕ) : ℚ := ((u:ℚ)/(n+1))^k

theorem normalized_order (F : Formula n) (scale k : ℕ) :
    mean F (scaled scale k) = ClauseSpectralSearch.raw F [] k/((2:ℚ)^n*((scale:ℚ)+1)^k) := by
  have h : ClauseSpectralSearch.raw F [] k = ∑ x : Fin n→Bool,(violations F x:ℚ)^k := by
    simp [ClauseSpectralSearch.raw,ClauseViolationMoments.moment_eq,ClauseViolationMoments.Extends]
  rw [h,mean,total]
  simp only [scaled,div_pow,←Finset.sum_div,div_div,mul_comm]

theorem every_order (n k : ℕ) :
    |mean (formula n true) (scaled n k) - mean (formula n false) (scaled n k)| ≤ 1/(2:ℚ)^n := by
  apply monotone_bound
  · intro a b h
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · unfold scaled
    positivity
  · simp [scaled,show (n:ℚ)+1≠0 by positivity]

/-- A single whole sequence lies within the same absolute tolerance of
both sequences. Dependence on the order chosen by the observer is allowed. -/
theorem common_moments (n : ℕ) : ∃ answers : ℕ→ℚ, ∀ s k,
    |answers k - mean (formula n s) (scaled n k)| ≤ 1/(2:ℚ)^(n+1) := by
  refine ⟨fun k => (mean (formula n true) (scaled n k)+mean (formula n false) (scaled n k))/2,?_⟩
  intro s k
  have h := (abs_le.mp (every_order n k))
  rw [pow_succ,←div_div]
  apply abs_le.mpr
  cases s <;> constructor <;> linarith [h.1,h.2]

end PhysicalPnp.ClauseMomentPrecision
