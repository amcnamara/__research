import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! A local consistency test for pairwise antiferromagnets. All proper
subsystems of an odd clique have compatible normalized tables. Their common
two-site reading beats an integer energy threshold that no spin state attains. -/

namespace PhysicalPnp.IsingMarginals

/-- Probability of one specified pattern when drawing without replacement
from an urn with m spins of each sign. -/
def mass (m a b : ℕ) : ℚ :=
  (m.descFactorial a:ℚ)*m.descFactorial b/(2*m).descFactorial (a+b)

theorem mass_nonneg (m a b : ℕ) : 0≤mass m a b := by unfold mass; positivity

private theorem fall_step (m a : ℕ) : (m.descFactorial (a+1):ℚ) = (m-a:ℚ)*m.descFactorial a := by
  rcases le_or_gt a m with le|gt
  · rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub le]
  · rw [Nat.descFactorial_succ,(Nat.descFactorial_eq_zero_iff_lt.mpr gt)]
    simp

theorem split (m a b : ℕ) (room : a+b<2*m) :
    mass m (a+1) b + mass m a (b+1) = mass m a b := by
  have d : 0<((2*m).descFactorial (a+b):ℚ) := by
    have nonzero : (2*m).descFactorial (a+b)≠0 :=
      fun zero => (Nat.not_lt_of_ge room.le) (Nat.descFactorial_eq_zero_iff_lt.mp zero)
    exact_mod_cast Nat.pos_of_ne_zero nonzero
  have gap : 0<(2*m:ℚ)-(a+b) := by exact_mod_cast (sub_pos.mpr (show (a:ℤ)+b<2*m by exact_mod_cast room))
  unfold mass
  rw [show a+1+b=a+b+1 by omega,← Nat.add_assoc a b 1,fall_step,fall_step m b,fall_step (2*m) (a+b)]
  push_cast
  field_simp [d.ne',gap.ne']
  ring

variable {V : Type*} [DecidableEq V]

/-- The prescribed one-sites and zero-sites are disjoint for a physical record. -/
def entry (m : ℕ) (ones zeros : Finset V) := mass m ones.card zeros.card

/-- Sum the two possible readings at each additional site. The sites in the
list may be encountered in any order. -/
def extensionsOf (f : ℕ → ℕ → ℚ) (ones zeros : Finset V) : List V → ℚ
  | [] => f ones.card zeros.card
  | i::rest => extensionsOf f (insert i ones) zeros rest + extensionsOf f ones (insert i zeros) rest

abbrev extensions (m : ℕ) := @extensionsOf V _ (mass m)

theorem restrict_of (k : ℕ) (f : ℕ → ℕ → ℚ)
    (add_site : ∀ a b, a+b<k → f (a+1) b+f a (b+1)=f a b)
    (sites : List V) (ones zeros : Finset V) (distinct : sites.Nodup)
    (fresh : ∀ i ∈ sites, i∉ones ∧ i∉zeros) (capacity : ones.card+zeros.card+sites.length ≤ k) :
    extensionsOf f ones zeros sites = f ones.card zeros.card := by
  induction sites generalizing ones zeros with
  | nil => rfl
  | cons i sites ih =>
    obtain ⟨unused,tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨one,zero⟩ := fresh i List.mem_cons_self
    have sep (j) (h : j∈sites) : j≠i ∧ j∉ones ∧ j∉zeros :=
      ⟨fun e => unused (e ▸ h),fresh j (List.mem_cons_of_mem _ h)⟩
    simp only [List.length_cons] at capacity
    rw [extensionsOf,ih _ _ tail (fun j h => ⟨by simp [(sep j h).1,(sep j h).2.1],(sep j h).2.2⟩)
      (by rw [Finset.card_insert_of_not_mem one]; omega),
      ih _ _ tail (fun j h => ⟨(sep j h).2.1,by simp [(sep j h).1,(sep j h).2.2]⟩)
      (by rw [Finset.card_insert_of_not_mem zero]; omega)]
    simp only [Finset.card_insert_of_not_mem one,Finset.card_insert_of_not_mem zero]
    exact add_site ones.card zeros.card (by omega)

theorem restrict (m : ℕ) (sites : List V) (ones zeros : Finset V) (distinct : sites.Nodup)
    (fresh : ∀ i ∈ sites, i∉ones ∧ i∉zeros) (capacity : ones.card+zeros.card+sites.length ≤ 2*m) :
    extensions m ones zeros sites = entry m ones zeros :=
  restrict_of (2*m) (mass m) (split m) sites ones zeros distinct fresh capacity

theorem normalized (m : ℕ) (sites : List V) (distinct : sites.Nodup) (fits : sites.length ≤ 2*m) :
    extensions m ∅ ∅ sites = 1 := by
  rw [restrict m sites _ _ distinct (by simp) (by simpa using fits)]
  simp [entry,mass]

def agreement (m : ℕ) : ℚ := mass m 2 0 + mass m 0 2

theorem pair_table (m : ℕ) (i j : V) (ne : i≠j) :
    entry m {i,j} ∅ + entry m ∅ {i,j} = agreement m := by
  simp [entry,agreement,ne]

theorem agreement_eq (m : ℕ) (pos : 0<m) : agreement m = (m-1:ℚ)/(2*m-1) := by
  have h : (1:ℚ) ≤ m := by exact_mod_cast pos
  have hm : (m:ℚ)≠0 := by linarith
  have hd : 2*(m:ℚ)-1≠0 := by linarith
  simp only [agreement,mass,Nat.descFactorial_zero,Nat.cast_one,Nat.add_zero,Nat.zero_add,
    mul_one,one_mul,show 2=1+1 by decide,fall_step,Nat.descFactorial_one]
  push_cast
  field_simp [hm,hd]
  ring

variable [Fintype V]

def color (s : V → Bool) (b : Bool) := Finset.univ.filter (fun i => s i=b)

/-- Two copies of each unordered unit bond, equivalently one per ordered
pair of distinct vertices. A bond charges one precisely when its ends agree. -/
def energy (s : V → Bool) : ℕ :=
  (Finset.univ.offDiag.filter (fun ij : V × V => s ij.1=s ij.2)).card

theorem energy_formula (s : V → Bool) :
    energy s + Fintype.card V = (color s true).card^2+(color s false).card^2 := by
  have pair : Finset.univ.offDiag.filter (fun ij : V × V => s ij.1=s ij.2) =
      (color s true).offDiag ∪ (color s false).offDiag := by
    ext ⟨i,j⟩
    cases a : s i <;> cases b : s j <;> simp [color,a,b]
  have apart : Disjoint (color s true).offDiag (color s false).offDiag := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ h q
    have a := (Finset.mem_offDiag.mp h).1
    have b := (Finset.mem_offDiag.mp q).1
    simp [color] at a b
    simp_all
  have total : (color s true).card+(color s false).card=Fintype.card V := by
    simpa [color] using Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.univ) (fun i => s i=true)
  have self (a : ℕ) : a≤a*a := by cases a <;> simp [Nat.mul_succ]
  have ht := self (color s true).card
  have hf := self (color s false).card
  rw [energy,pair,Finset.card_union_of_disjoint apart,Finset.offDiag_card,Finset.offDiag_card]
  simp only [sq]
  omega

theorem ground_lower (m : ℕ) (s : Fin (2*m+1) → Bool) : 2*m^2 ≤ energy s := by
  let a := (color s true).card
  let b := (color s false).card
  have size : a+b=2*m+1 := by
    simpa [a,b,color] using Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.univ) (fun i => s i=true)
  have eq : energy s+(2*m+1)=a^2+b^2 := by simpa [a,b] using energy_formula s
  have ai : (a:ℤ)+b=2*(m:ℤ)+1 := by exact_mod_cast size
  have ei : (energy s:ℤ)+(2*(m:ℤ)+1)=(a:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast eq
  have round : 0 ≤ ((a:ℤ)-m)*((a:ℤ)-m-1) := by
    rcases le_or_gt (a:ℤ) m with low|high
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have bi : (b:ℤ)=2*m+1-a := by omega
  rw [bi] at ei
  have lower : 2*(m:ℤ)^2≤energy s := by nlinarith only [round,ei]
  exact_mod_cast lower

def balanced (m : ℕ) (i : Fin (2*m+1)) := decide (i.val<m)

theorem ground_attained (m : ℕ) : energy (balanced m) = 2*m^2 := by
  let cut : Fin (2*m+1) := ⟨m,by omega⟩
  have red : color (balanced m) true = Finset.Iio cut := by
    ext i
    simp [color,balanced,cut,Fin.lt_def]
  have hi : (color (balanced m) true).card=m := by rw [red,Fin.card_Iio]
  have all := Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.univ) (fun i => balanced m i=true)
  have total : (color (balanced m) true).card+(color (balanced m) false).card=2*m+1 := by
    simpa [color] using all
  have lo : (color (balanced m) false).card=m+1 := by omega
  have value := energy_formula (balanced m)
  rw [Fintype.card_fin,hi,lo] at value
  nlinarith

def tableEnergy (m : ℕ) : ℚ :=
  ((Finset.univ : Finset (Fin (2*m+1))).offDiag.card:ℚ)*agreement m

/-- Although every proper set of sites has a normalized, consistent table, its
mean energy lies below the impossible integer level 2m²−1. -/
theorem false_threshold {m : ℕ} (pos : 0<m) :
    tableEnergy m ≤ 2*(m:ℚ)^2-1 ∧ ∀ s : Fin (2*m+1) → Bool, 2*m^2-1 < energy s := by
  have h : (1:ℚ)≤m := by exact_mod_cast pos
  have den : 0 < 2*(m:ℚ)-1 := by linarith
  constructor
  · rw [tableEnergy,agreement_eq m pos,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin]
    have le : 2*m+1≤(2*m+1)*(2*m+1) := by nlinarith
    rw [Nat.cast_sub le,← mul_div_assoc,div_le_iff₀ den]
    push_cast
    nlinarith
  · intro s
    have lower := ground_lower m s
    have sqpos : 0<m^2 := pow_pos pos _
    omega

theorem global_agreement_bound (m : ℕ) (p : (Fin (2*m+1) → Bool) → ℚ)
    (prob : ∀ s, 0≤p s) (norm : ∑ s, p s=1)
    (q : ℚ) (agreements : ∀ i j : Fin (2*m+1), i≠j → (∑ s, if s i=s j then p s else 0)=q) :
    2*(m:ℚ)^2 ≤ ((Finset.univ : Finset (Fin (2*m+1))).offDiag.card:ℚ)*q := by
  let pairs := (Finset.univ : Finset (Fin (2*m+1))).offDiag
  have mean : (∑ s, p s*(energy s:ℚ)) = (pairs.card:ℚ)*q := by
    have each (s : Fin (2*m+1) → Bool) : p s*(energy s:ℚ) =
        ∑ e ∈ pairs, if s e.1=s e.2 then p s else 0 := by
      simp [energy,pairs,Finset.sum_ite, mul_comm]
    rw [Finset.sum_congr rfl (fun s _ => each s),Finset.sum_comm]
    calc
      _ = ∑ _ ∈ pairs, q := Finset.sum_congr rfl fun ij hj => agreements _ _ (Finset.mem_offDiag.mp hj).2.2
      _ = _ := by simp
  have lower : 2*(m:ℚ)^2 ≤ ∑ s, p s*(energy s:ℚ) := calc
    _ = ∑ s, p s*(2*(m:ℚ)^2) := by rw [← Finset.sum_mul,norm,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by exact_mod_cast ground_lower m s) (prob s)
  exact lower.trans mean.le

theorem no_global_law {m : ℕ} (pos : 0<m) (p : (Fin (2*m+1) → Bool) → ℚ)
    (prob : ∀ s, 0≤p s) (norm : ∑ s, p s=1)
    (agreements : ∀ i j : Fin (2*m+1), i≠j → (∑ s, if s i=s j then p s else 0)=agreement m) : False := by
  have lower : 2*(m:ℚ)^2 ≤ tableEnergy m := global_agreement_bound m p prob norm _ agreements
  linarith only [lower,(false_threshold pos).1]

end PhysicalPnp.IsingMarginals
