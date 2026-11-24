import PhysicalPnp.TourSwitchClauseRaw
import PhysicalPnp.ClauseLocalBlocksPack

/-! Build the public successor bank from the original binary file. The meter
counts list-cell visits, array accesses and writes, Boolean operations and
integer arithmetic on individual indices, including quotient and remainder.
The packed-name parser supplies its own word-operation account. -/
namespace PhysicalPnp.TourSwitchClauseRouter.Preparation

open Std.Sat
open ClauseEnergyPolynomial (Meter)
open SpectralRawFormula (Packed)
open TourSwitchMerge (Table initial)

/-- Test divisors from `k+1` down through 2, stopping at the first divisor. -/
def noDivisor (p : ℕ) : ℕ → Meter Bool
  | 0 => ⟨true,1⟩
  | k+1 =>
    if p%(k+2)=0 then ⟨false,4⟩ else
      let rest := noDivisor p k
      ⟨rest.value,rest.work+4⟩

theorem noDivisor_iff (p k : ℕ) :
    (noDivisor p k).value=true ↔ ∀ d, 2≤d → d≤k+1 → ¬d∣p := by
  induction k with
  | zero => simp [noDivisor]; omega
  | succ k ih =>
    by_cases hit : p%(k+2)=0
    · simp only [noDivisor,if_pos hit,Bool.false_eq_true,false_iff,not_forall]
      exact ⟨k+2,by omega,by omega,fun h=>h (Nat.dvd_of_mod_eq_zero hit)⟩
    · simp only [noDivisor,if_neg hit,ih]
      constructor
      · intro prior d lo hi hd
        by_cases eq : d=k+2
        · exact hit (Nat.mod_eq_zero_of_dvd (eq ▸ hd))
        · exact prior d lo (by omega) hd
      · intro h d lo hi
        exact h d lo (by omega)

theorem noDivisor_work (p k : ℕ) : (noDivisor p k).work≤4*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [noDivisor]; split <;> dsimp <;> omega

/-- Explicit test used in the ordered Bertrand search. -/
def trial (t p : ℕ) : Meter Bool :=
  if t+1<p then
    let d := noDivisor p (p-2)
    ⟨d.value,d.work+4⟩
  else ⟨false,3⟩

theorem trial_value (t p : ℕ) : (trial t p).value=trialPrime t p := by
  apply Bool.eq_iff_iff.mpr
  by_cases h : t+1<p
  · simp only [trial,h,if_true,trialPrime,decide_eq_true_eq,true_and,noDivisor_iff,
      Nat.prime_def_lt']
    constructor
    · intro ok
      exact ⟨by omega,fun d lo hi=>ok d lo (by omega)⟩
    · intro ok d lo hi
      exact ok.2 d lo (by omega)
  · simp [trial,trialPrime,h]

private theorem trial_work (t p : ℕ) : (trial t p).work≤4*p+5 := by
  unfold trial
  split <;> dsimp
  · have := noDivisor_work p (p-2)
    omega
  · omega

private def first (t : ℕ) : List ℕ → Meter (Option ℕ)
  | [] => ⟨none,1⟩
  | p::ps =>
    let test := trial t p
    if test.value then ⟨some p,test.work+2⟩ else
      let rest := first t ps
      ⟨rest.value,test.work+rest.work+2⟩

private theorem first_value (t : ℕ) (ps : List ℕ) :
    (first t ps).value=ps.find? (trialPrime t) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases h:trialPrime t p <;> simp [first,trial_value,h,ih]

private theorem first_work (t M : ℕ) (ps : List ℕ) (bound : ∀p∈ps,p≤M) :
    (first t ps).work≤1+ps.length*(4*M+7) := by
  induction ps with
  | nil => simp [first]
  | cons p ps ih =>
    have lp := bound p (List.mem_cons_self)
    have tail := ih (fun x h=>bound x (List.mem_cons_of_mem _ h))
    have here := trial_work t p
    simp only [first,List.length_cons,Nat.add_mul,one_mul]
    split <;> dsimp <;> omega

/-- The range constructor and final option inspection are also charged. -/
def primeReport (t : ℕ) : Meter ℕ :=
  let M := 2*(t+1)
  let r := first t (List.range (M+1))
  ⟨r.value.getD 2,r.work+3*(M+1)+5⟩

theorem prime_value (t : ℕ) : (primeReport t).value=modulus t := by
  simp [primeReport,first_value,modulus]

theorem prime_work (t : ℕ) : (primeReport t).work≤64*(t+1)^2 := by
  let M := 2*(t+1)
  have bound := first_work t M (List.range (M+1))
    (fun _ h=>Nat.le_of_lt_succ (List.mem_range.mp h))
  simp only [List.length_range] at bound
  change (first t (List.range (M+1))).work+3*(M+1)+5≤_
  dsimp [M] at bound ⊢
  nlinarith only [bound,Nat.zero_le t,Nat.zero_le (t*t)]

end PhysicalPnp.TourSwitchClauseRouter.Preparation
