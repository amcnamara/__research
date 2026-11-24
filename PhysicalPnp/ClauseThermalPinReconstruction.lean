import PhysicalPnp.ClauseThermalPinGrid
import PhysicalPnp.ClauseWalshTemplate
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Reconstructing a ternary clause energy from false-pin means

Pin every site of a selected set to false and leave every other site
independently fair. A Walsh character then averages to one if its full support
is pinned and zero otherwise. The readings are subset sums of the integer
Walsh coefficients, with a common scale of eight. Inverting these subset sums
recovers the energy on every assignment.
-/

namespace PhysicalPnp.ClauseThermalPinReconstruction

open LocalReferenceSpin (Formula)
open ClauseThermalPinTomography (WidthAtMost observed rates)
open ClauseProductMean (mass bitMass)
open ClauseWalsh (character)
open ClauseWalshTemplate (coefficient slots)
open private localFactor full_product from PhysicalPnp.ClauseWalshCharacters
open private by_support from PhysicalPnp.ClauseWalsh

abbrev Support (n : ℕ) := Finset (Fin n)

/-- The sole pin polarity used by the procedure. -/
def reading (F : Formula n) (s : Support n) : ℚ := observed F s (fun _ => false)

theorem character_mean (s t : Support n) :
    (∑ x : Fin n→Bool, mass (rates s (fun _ => false)) x*(character t x:ℚ)) =
      if t⊆s then 1 else 0 := by
  let f (i : Fin n) (b : Bool) := bitMass (rates s (fun _ => false) i) b*(localFactor t i b:ℚ)
  have factor (x : Fin n→Bool) :
      mass (rates s (fun _ => false)) x*(character t x:ℚ)=∏ i, f i (x i) := by
    simp only [f,mass,full_product,Int.cast_prod,Finset.prod_mul_distrib]
  simp_rw [factor]
  rw [←Fintype.prod_sum f]
  have one (i : Fin n) : (∑ b, f i b) = if i∈t ∧ i∉s then 0 else 1 := by
    by_cases ht : i∈t <;> by_cases hs : i∈s <;>
      norm_num [f,localFactor,rates,bitMass,Fintype.sum_bool,CubicEncoding.sign,ht,hs]
  simp_rw [one]
  by_cases sub : t⊆s
  · rw [if_pos sub]
    apply Finset.prod_eq_one
    intro i _
    exact if_neg (fun h => h.2 (sub h.1))
  · obtain ⟨i,ht,hs⟩ := Finset.not_subset.mp sub
    rw [if_neg sub]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_pos ⟨ht,hs⟩)

/-- The preferred integer ticks are sums of the scaled Walsh coefficients
over subsets of the pinned support, even for tautologies or repeated names. -/
theorem subset_sum (F : Formula n) (narrow : WidthAtMost F 3) (s : Support n) :
    8*reading F s = ((∑ t ∈ s.powerset, coefficient F t : ℤ):ℚ) := by
  let p := rates s (fun _ => false)
  have expanded (x : Fin n→Bool) : (8:ℚ)*EqualityChainCut.violations F x =
      ∑ t : Support n, (coefficient F t:ℚ)*(character t x:ℚ) := by
    have eq : (8:ℤ)*EqualityChainCut.violations F x=
        ∑ t : Support n,coefficient F t*character t x :=
      (ClauseWalsh.rawAt_exact 3 F narrow x).symm.trans (by_support _ x)
    exact_mod_cast eq
  calc
    8*reading F s = ∑ x : Fin n→Bool, mass p x*(8*EqualityChainCut.violations F x) := by
      simp [reading,observed,ClauseProductMean.mean_eq,p,Finset.mul_sum,mul_left_comm]
    _ = ∑ t : Support n,(coefficient F t:ℚ)*∑ x : Fin n→Bool,mass p x*(character t x:ℚ) := by
      simp_rw [expanded,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      simp only [p,character_mean,mul_ite,mul_one,mul_zero,Int.cast_sum]
      rw [←Finset.sum_filter]
      congr 1
      ext u
      simp

/-- Round a rational response to the nearest eighth, reporting the integer numerator. -/
def ticks (r : ℚ) : ℤ := ⌊8*r+1/2⌋

theorem ticks_of_close {a r : ℚ} {z : ℤ} (grid : 8*a=(z:ℚ)) (close : |r-a|<1/16) :
    ticks r=z := by
  apply Int.floor_eq_iff.mpr
  obtain ⟨lo,hi⟩ := abs_lt.mp close
  constructor <;> linarith

private theorem proper_subset {s t : Support n} (h : t∈s.powerset.erase s) : t.card<s.card := by
  have ne := Finset.ne_of_mem_erase h
  have sub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase h)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)

/-- Subset inversion with a fixed recursion budget of three for ternary formulas. -/
def invert (r : Support n→ℤ) : ℕ → Support n → ℤ
  | 0,s => r s
  | k+1,s => r s - ∑ t ∈ s.powerset.erase s, invert r k t

theorem invert_correct (r c : Support n→ℤ) (s : Support n) (k : ℕ) (small : s.card≤k)
    (valid : ∀ t⊆s, r t=∑ u ∈ t.powerset, c u) : invert r k s=c s := by
  induction k generalizing s with
  | zero =>
    have e : s=∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    simpa [invert] using valid ∅ (by simp)
  | succ k ih =>
    have rest (t : Support n) (ht : t∈s.powerset.erase s) : invert r k t=c t := by
      have sub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht)
      have lt := proper_subset ht
      exact ih t (by omega) (fun u hu => valid u (hu.trans sub))
    rw [invert,Finset.sum_congr rfl rest,valid s Finset.Subset.rfl]
    have split := Finset.sum_erase_add _ c (Finset.mem_powerset.mpr (Finset.Subset.rfl : s⊆s))
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using split.symm)

abbrev Readings (n : ℕ) := List (Support n × ℚ)

/-- The reader is called once for each distinct mounted support. The resulting
list can be reused for every later coefficient and candidate assignment. -/
def acquire (read : Support n→ℚ) : Readings n := (slots n).map (fun s => (s,read s))

def lookup (s : Support n) : Readings n → ℚ
  | [] => 0
  | (t,v)::xs => if s=t then v else lookup s xs

private theorem lookup_map (ts : List (Support n)) (read : Support n→ℚ) (s : Support n) (h : s∈ts) :
    lookup s (ts.map (fun t => (t,read t)))=read s := by
  induction ts with
  | nil => contradiction
  | cons t ts ih => by_cases eq : s=t <;> simp_all [lookup]

theorem lookup_acquire (read : Support n→ℚ) (s : Support n) (h : s.card≤3) :
    lookup s (acquire read)=read s :=
  lookup_map _ _ _ ((ClauseWalshTemplate.mem_slots s).mpr h)

/-- Build the full public support list with its recovered integer coefficients.
The clause file itself is absent from the decoder. -/
def reconstruct (data : Readings n) : ClauseWalsh.Terms n :=
  (slots n).map (fun s => (s,invert (fun t => ticks (lookup t data)) 3 s))

theorem reconstruct_eq (F : Formula n) (narrow : WidthAtMost F 3) (data : Readings n)
    (close : ∀ s : Support n,s.card≤3 → |lookup s data-reading F s|<1/16) :
    reconstruct data=ClauseWalshTemplate.records F := by
  apply List.map_congr_left
  intro s h
  have small := (ClauseWalshTemplate.mem_slots s).mp h
  congr 1
  apply invert_correct _ _ s 3 small
  intro t sub
  exact ticks_of_close (subset_sum F narrow t) (close t ((Finset.card_le_card sub).trans small))

/-- Evaluate the reconstructed energy as the actual natural number of violated clauses. -/
def energy (out : ClauseWalsh.Terms n) (x : Fin n→Bool) : ℕ :=
  (ClauseWalsh.evaluate x out).toNat / 8

theorem energy_eq (F : Formula n) (narrow : WidthAtMost F 3) (read : Support n→ℚ)
    (close : ∀ s : Support n,s.card≤3 → |read s-reading F s|<1/16) (x : Fin n→Bool) :
    energy (reconstruct (acquire read)) x=EqualityChainCut.violations F x := by
  have bounds (s : Support n) (h : s.card≤3) : |lookup s (acquire read)-reading F s|<1/16 := by
    rw [lookup_acquire read s h]; exact close s h
  rw [energy,reconstruct_eq F narrow _ bounds,ClauseWalshTemplate.exact F narrow x]
  change (((8*EqualityChainCut.violations F x:ℕ):ℤ).toNat)/8=_
  rw [Int.toNat_natCast, Nat.mul_div_cancel_left _ (by decide : 0<8)]

theorem exact_energy (F : Formula n) (narrow : WidthAtMost F 3) (x : Fin n→Bool) :
    energy (reconstruct (acquire (reading F))) x=EqualityChainCut.violations F x :=
  energy_eq F narrow _ (fun _ _ => by norm_num) x

end PhysicalPnp.ClauseThermalPinReconstruction
