import PhysicalPnp.ClauseProductMean
import PhysicalPnp.WarmTerminal

/-! One unpinned Boolean terminal with a finite budget of incident signed unit
bonds. Hidden variables may have arbitrary common nonnegative weights,
including hard exterior pins. Parallel records and self-loops are allowed in
the lower bound. A simple star attains it using distinct pinned references. -/
namespace PhysicalPnp.ProductFieldContact

open SignedCut (Network)
open ClauseProductMean (bitMass mean)
open LocalReferenceSpin (Formula)

variable {H E R : Type*}

def hold (b : Bool) (a : H→Bool) : Option H→Bool
  | none => b
  | some h => a h

/-- Index a common hidden sample space by R. Multiple records may encode the
same hidden assignment; their weights add. -/
def sector [Fintype E] [Fintype R] (G : Network (Option H) E) (z : ℚ)
    (w : R→ℚ) (hidden : R→H→Bool) (b : Bool) :=
  WarmTerminal.weight G z w (fun r=>hold b (hidden r))

def total (Z : Bool→ℚ) := Z false+Z true
def population (Z : Bool→ℚ) (b : Bool) := Z b/total Z

def contacts [Fintype E] [DecidableEq H] (G : Network (Option H) E) :=
  (GibbsPatterns.neighbors G none).card

theorem sector_nonneg [Fintype E] [Fintype R] (G : Network (Option H) E) (z : ℚ) (hz : 0≤z)
    (w : R→ℚ) (hw : ∀r,0≤w r) (hidden : R→H→Bool) (b : Bool) :
    0≤sector G z w hidden b :=
  Finset.sum_nonneg fun r _=>mul_nonneg (hw r) (pow_nonneg hz _)

/-- Flipping only the terminal converts every matching hidden record to one
in the other sector. Its weight drops by a factor of at most z raised to
the number of terminal contacts. -/
theorem sector_ratio [Fintype E] [Fintype R] [DecidableEq H] (G : Network (Option H) E)
    (D : ℕ) (budget : contacts G≤D) (z : ℚ) (hz : 0≤z) (warm : z≤1)
    (w : R→ℚ) (hw : ∀r,0≤w r) (hidden : R→H→Bool) (b : Bool) :
    z^D*sector G z w hidden b ≤ sector G z w hidden (!b) := by
  let A : Finset (Option H) := {none}
  let side (v : Option H) := decide (v∈A)
  have size : WarmTerminal.cutSize G side≤D := by
    have d := WarmTerminal.cut_le_area G A D (by
      intro v mem
      have e : v=none := Finset.mem_singleton.mp mem
      exact e ▸ budget)
    simpa [side,A] using d
  have flip (r : R) : hold (!b) (hidden r)=SignedCut.flip (hold b (hidden r)) side := by
    funext v
    cases v with
    | none => cases b <;> rfl
    | some h => simp [hold,SignedCut.flip,side,A]
  have ratio := WarmTerminal.cut_bound G hz warm w hw
    (fun r=>hold b (hidden r)) (fun r=>hold (!b) (hidden r)) side (Equiv.refl R) (fun _=>rfl) flip
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz warm size)
    (sector_nonneg G z hz w hw hidden b)).trans ratio

theorem contact_floor [Fintype E] [Fintype R] [DecidableEq H] (G : Network (Option H) E)
    (D : ℕ) (budget : contacts G≤D) (z : ℚ) (hz : 0≤z) (warm : z≤1)
    (w : R→ℚ) (hw : ∀r,0≤w r) (hidden : R→H→Bool)
    (positive : 0<total (sector G z w hidden)) (b : Bool) :
    z^D/(1+z^D)≤population (sector G z w hidden) (!b) := by
  have ratio := sector_ratio G D budget z hz warm w hw hidden b
  rw [population,div_le_div_iff₀ (by positivity) positive]
  unfold total
  cases b <;> simp only [Bool.not_true,Bool.not_false] at ratio ⊢ <;> linarith

def repeated (m : ℕ) (b : Bool) : Formula 1 := List.replicate m [(0,b)]

/-- The expectation of repeated unary penalties uses only the one-site marginal. -/
def score (m : ℕ) (Z : Bool→ℚ) (b : Bool) :=
  mean (repeated m b) (fun _=>population Z true)

theorem score_eq (m : ℕ) (Z : Bool→ℚ) (pos : 0<total Z) (b : Bool) :
    score m Z b=(m:ℚ)*population Z (!b) := by
  have complement : 1-population Z true=population Z false := by
    rw [population,population,sub_eq_iff_eq_add,←add_div]
    change 1=total Z/total Z
    exact (div_self (ne_of_gt pos)).symm
  cases b <;> simp [score,repeated,mean,ClauseProductMean.unit,bitMass,complement]

/-- Numbered finite devices suffice for the attainment problem. The general
contact_floor theorem accepts arbitrary hidden and bond index types. -/
structure Device where
  hiddenSites : ℕ
  edges : ℕ
  records : ℕ
  graph : Network (Option (Fin hiddenSites)) (Fin edges)
  w : Fin records→ℚ
  hidden : Fin records→Fin hiddenSites→Bool
  nonnegative : ∀ r,0≤w r

def Device.Z (d : Device) (z : ℚ) := sector d.graph z d.w d.hidden

/-- D distinct degree-one exterior spins are pinned to the desired bit. -/
def star (D : ℕ) (b : Bool) : Device where
  hiddenSites := D
  edges := D
  records := 1
  graph := ⟨fun _=>none,fun e=>some e,fun _=>false⟩
  w := fun _=>1
  hidden := fun _ _=>b
  nonnegative _ := by decide

theorem star_contacts (D : ℕ) (b : Bool) : contacts (star D b).graph=D := by
  simp [contacts,GibbsPatterns.neighbors,star]

theorem star_sector (D : ℕ) (b q : Bool) (z : ℚ) :
    (star D b).Z z q=if q=b then 1 else z^D := by
  cases q <;> cases b <;> simp [Device.Z,sector,star,WarmTerminal.weight,SignedCut.energy,
    SignedCut.cost,hold,IsingSignedPatch.edgeCost,HotChain.mismatch]

theorem star_total (D : ℕ) (b : Bool) (z : ℚ) : total ((star D b).Z z)=1+z^D := by
  cases b <;> simp [total,star_sector,add_comm]

theorem star_error (D : ℕ) (b : Bool) (z : ℚ) :
    population ((star D b).Z z) (!b)=z^D/(1+z^D) := by
  rw [population,star_total,star_sector]; cases b <;> rfl

def Achievable (z : ℚ) (D m : ℕ) (b : Bool) (limit : ℚ) : Prop :=
  ∃ d : Device, contacts d.graph≤D ∧ 0<total (d.Z z) ∧ score m (d.Z z) b<limit

theorem achievable_iff (z : ℚ) (hz : 0≤z) (warm : z≤1) (D m : ℕ) (b : Bool) (limit : ℚ) :
    Achievable z D m b limit ↔ (m:ℚ)*(z^D/(1+z^D))<limit := by
  constructor
  · rintro ⟨d,budget,positive,hit⟩
    rw [score_eq _ _ positive] at hit
    exact (mul_le_mul_of_nonneg_left (contact_floor d.graph D budget z hz warm d.w d.nonnegative
      d.hidden positive b) (by positivity : (0:ℚ)≤m)).trans_lt hit
  · intro hit
    have positive : 0<total ((star D b).Z z) := by rw [star_total]; positivity
    exact ⟨star D b,(star_contacts D b).le,positive,by rwa [score_eq _ _ positive,star_error]⟩

private theorem dyadic (D : ℕ) : (1/2:ℚ)^D/(1+(1/2:ℚ)^D)=1/((2:ℚ)^D+1) := by
  rw [one_div_pow]
  field_simp

theorem one_iff (D m : ℕ) (b : Bool) : Achievable (1/2) D m b 1 ↔ m≤2^D := by
  rw [achievable_iff _ (by norm_num) (by norm_num),dyadic,←div_eq_mul_one_div,
    div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast (Nat.lt_succ_iff (m:=m) (n:=2^D))

theorem half_iff (D m : ℕ) (b : Bool) : Achievable (1/2) D m b (1/2) ↔ 2*m≤2^D := by
  rw [achievable_iff _ (by norm_num) (by norm_num),dyadic,←div_eq_mul_one_div,
    div_lt_iff₀ (by positivity)]
  have nat : (2:ℚ)*m<(2:ℚ)^D+1 ↔ 2*m≤2^D := by exact_mod_cast (Nat.lt_succ_iff (m:=2*m) (n:=2^D))
  rw [←nat]
  constructor <;> intro h <;> linarith

theorem four_contacts [Fintype E] [Fintype R] [DecidableEq H] (G : Network (Option H) E)
    (budget : contacts G≤4) (w : R→ℚ) (hw : ∀r,0≤w r) (hidden : R→H→Bool)
    (positive : 0<total (sector G (3/4) w hidden)) (b : Bool) :
    81/337≤population (sector G (3/4) w hidden) (!b) := by
  convert contact_floor G 4 budget (3/4) (by norm_num) (by norm_num) w hw hidden positive b using 1
  norm_num

end PhysicalPnp.ProductFieldContact
