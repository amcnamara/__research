import PhysicalPnp.WarmScanCoupling
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A discrete Metropolis update proposes one uniformly selected site at each
tick. An infeasible toggle is rejected. An energy rise on every feasible
exit limits the probability of ever reaching a target during a finite run. -/
namespace PhysicalPnp.DetectorPlacementMetropolis

open GibbsBarrier (Kernel average hit mark)
open scoped BigOperators

noncomputable section

variable {A I : Type*}

def escape [Fintype A] (K : Kernel A) (s : A) := 1-K.prob s s

private theorem diagonal_le [Fintype A] (K : Kernel A) (s : A) : K.prob s s≤1 := by
  classical
  rw [←K.total s]
  exact Finset.single_le_sum (fun y _=>K.nonneg s y) (Finset.mem_univ s)

private theorem average_at [Fintype A] (K : Kernel A) (s : A) (f : A→ℝ) (bound : ∀y,f y≤1) :
    average K f s≤1-K.prob s s*(1-f s) := by
  classical
  calc
    _ ≤ ∑y,K.prob s y*(1-(if y=s then 1-f s else 0)) := by
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (K.nonneg s y)
      by_cases same : y=s
      · simp [same]
      · simpa [same] using bound y
    _ = _ := by simp [mul_sub,mul_ite,Finset.sum_sub_distrib,K.total]

/-- Any path hitting this goal must first leave the starting state. -/
theorem hit_geometric [Fintype A] (K : Kernel A) (s : A) (goal : A→Prop) [DecidablePred goal]
    (excluded : ¬goal s) (t : ℕ) : hit K goal t s≤1-(K.prob s s)^t := by
  induction t with
  | zero=>simp [hit,mark,excluded]
  | succ t ih=>
    rw [hit,if_neg excluded]
    apply (average_at K s _ (fun y=>(GibbsBarrier.hit_mem K goal t y).2)).trans
    have step := mul_le_mul_of_nonneg_left (show (K.prob s s)^t ≤ 1-hit K goal t s by linarith)
      (K.nonneg s s)
    rw [pow_succ]; linarith [mul_comm (K.prob s s) ((K.prob s s)^t)]

/-- Exact time to the first departure. This event includes a later return
to s provided the path had already left. -/
theorem first_departure [Fintype A] [DecidableEq A] (K : Kernel A) (s : A) (t : ℕ) :
    hit K (fun u=>u≠s) t s=1-(K.prob s s)^t := by
  have other (u : A) (ne : u≠s) (k : ℕ) : hit K (fun y=>y≠s) k u=1 := by
    cases k <;> simp [hit,mark,ne]
  induction t with
  | zero=>simp [hit,mark]
  | succ t ih=>
    have atState (y : A) : hit K (fun u=>u≠s) t y=1-(if y=s then (K.prob s s)^t else 0) := by
      by_cases eq : y=s
      · subst y; simpa using ih
      · simp [eq,other y eq t]
    simp only [hit,ne_eq,not_true_eq_false,if_false,average]
    simp only [atState,mul_sub,mul_one,mul_ite,mul_zero,Finset.sum_sub_distrib,K.total,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,pow_succ,mul_comm (K.prob s s)]

theorem hit_geometric_of_escape [Fintype A] (K : Kernel A) (s : A) (goal : A→Prop)
    [DecidablePred goal] (excluded : ¬goal s) (q : ℝ) (upper : q≤1)
    (exit_le : escape K s≤q) (t : ℕ) : hit K goal t s≤1-(1-q)^t := by
  apply (hit_geometric K s goal excluded t).trans
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (sub_nonneg.mpr upper)
  unfold escape at exit_le
  linarith

/-- On an arbitrary finite time-homogeneous Markov chain, this bound uses
only the one-step probability of leaving s. The event includes all visits
up to and including tick t. -/
theorem hit_bound [Fintype A] (K : Kernel A) (s : A) (goal : A→Prop) [DecidablePred goal]
    (excluded : ¬goal s) (q : ℝ) (exit_le : escape K s≤q) (t : ℕ) :
    hit K goal t s ≤ (t:ℝ)*q := by
  apply (hit_geometric K s goal excluded t).trans
  have a:=K.nonneg s s
  have b:=diagonal_le K s
  have geom : ∀k : ℕ,1-(K.prob s s)^k≤(k:ℝ)*(1-K.prob s s) := by
    intro k; induction k with
    | zero=>simp
    | succ k ih=>
      have tail:=mul_le_of_le_one_left (sub_nonneg.mpr b) (pow_le_one₀ a b (n:=k))
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,tail]
  exact (geom t).trans (mul_le_mul_of_nonneg_left exit_le (Nat.cast_nonneg t))

variable [DecidableEq I]

def toggle (s : Finset I) (i : I) := if i∈s then s.erase i else insert i s

@[simp] theorem toggle_twice (s : Finset I) (i : I) : toggle (toggle s i) i=s := by
  by_cases mem : i∈s <;> simp [toggle,mem]

theorem toggle_ne (s : Finset I) (i : I) : toggle s i≠s := by
  intro same
  have member : i∈toggle s i ↔ i∈s := by rw [same]
  by_cases mem : i∈s <;> simp [toggle,mem] at member

/-- Ineligible layouts outside the allowed state space are frozen; from any
allowed start the chain remains inside that space. -/
def acceptance (valid : Finset I→Prop) [DecidablePred valid] (E : Finset I→ℝ)
    (β : ℝ) (s : Finset I) (i : I) : ℝ :=
  if valid s ∧ valid (toggle s i) then min 1 (Real.exp (-β*(E (toggle s i)-E s))) else 0

theorem acceptance_bounds (valid : Finset I→Prop) [DecidablePred valid] (E : Finset I→ℝ)
    (β : ℝ) (s : Finset I) (i : I) : 0≤acceptance valid E β s i ∧ acceptance valid E β s i≤1 := by
  unfold acceptance
  split
  · exact ⟨le_min zero_le_one (Real.exp_pos _).le,min_le_left ..⟩
  · norm_num

variable [Fintype I]

def site (valid : Finset I→Prop) [DecidablePred valid] (E : Finset I→ℝ)
    (β : ℝ) (i : I) : Kernel (Finset I) where
  prob s u := (if u=s then 1-acceptance valid E β s i else 0) +
    (if u=toggle s i then acceptance valid E β s i else 0)
  nonneg s u := by
    obtain ⟨lo,hi⟩:=acceptance_bounds valid E β s i
    exact add_nonneg (ite_nonneg (sub_nonneg.mpr hi) le_rfl)
      (ite_nonneg lo le_rfl)
  total s := by simp [Finset.sum_add_distrib]

variable [Nonempty I]

/-- The returned kernel includes its real nonnegative transition matrix and
its checked row sums. Each tick independently selects one of the finitely
many sites, including sites whose proposed update will be rejected. -/
def chain (valid : Finset I→Prop) [DecidablePred valid] (E : Finset I→ℝ) (β : ℝ) : Kernel (Finset I) :=
  GibbsSingleSpin.mixture (WarmScanCoupling.uniform I) (site valid E β)

theorem local_step (valid : Finset I→Prop) [DecidablePred valid] (E : Finset I→ℝ) (β : ℝ)
    {s u : Finset I} (positive : 0<(chain valid E β).prob s u) :
    u=s ∨ ∃i,u=toggle s i ∧ valid s ∧ valid u := by
  apply GibbsSingleSpin.mixture_support (WarmScanCoupling.uniform I) (site valid E β)
    (fun s u=>u=s ∨ ∃i,u=toggle s i ∧ valid s ∧ valid u) _ positive
  intro i a b step
  by_cases same : b=a
  · exact Or.inl same
  · by_cases moved : b=toggle a i
    · by_cases ok : valid a ∧ valid b
      · exact Or.inr ⟨i,moved,ok⟩
      · have no : ¬(valid a ∧ valid (toggle a i)) := by simpa only [←moved] using ok
        simp only [site,if_neg same,if_pos moved,acceptance,if_neg no,zero_add,lt_self_iff_false] at step
    · simp [site,same,moved] at step

theorem escape_eq (valid : Finset I→Prop) [DecidablePred valid] (E : Finset I→ℝ) (β : ℝ)
    (s : Finset I) :
    escape (chain valid E β) s=(∑i,acceptance valid E β s i)/(Fintype.card I:ℝ) := by
  let law:=WarmScanCoupling.uniform I
  have self (i : I) : (site valid E β i).prob s s=1-acceptance valid E β s i := by
    simp [site,Ne.symm (toggle_ne s i)]
  change 1-(∑i,law.p i*(site valid E β i).prob s s)=_
  simp only [self,mul_sub,mul_one,Finset.sum_sub_distrib,law.total,sub_sub_cancel]
  change (∑i,1/(Fintype.card I:ℝ)*acceptance valid E β s i)=_
  rw [←Finset.mul_sum]
  simp [div_eq_mul_inv,mul_comm]

theorem trap_escape (valid : Finset I→Prop) [DecidablePred valid] (E : Finset I→ℝ)
    (β : ℝ) (hβ : 0≤β) (s : Finset I) (δ : ℝ)
    (uphill : ∀i,valid (toggle s i) → δ≤E (toggle s i)-E s) :
    escape (chain valid E β) s≤Real.exp (-β*δ) := by
  rw [escape_eq,div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=I))]
  have one (i : I) : acceptance valid E β s i≤Real.exp (-β*δ) := by
    unfold acceptance
    split
    next ok => exact (min_le_right ..).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (uphill i ok.2) (neg_nonpos.mpr hβ)))
    next => exact (Real.exp_pos _).le
  simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)

theorem trap_hit (valid : Finset I→Prop) [DecidablePred valid] (E : Finset I→ℝ)
    (β : ℝ) (hβ : 0≤β) (s : Finset I) (δ : ℝ)
    (uphill : ∀i,valid (toggle s i) → δ≤E (toggle s i)-E s)
    (goal : Finset I→Prop) [DecidablePred goal] (excluded : ¬goal s) (t : ℕ) :
    hit (chain valid E β) goal t s≤(t:ℝ)*Real.exp (-β*δ) :=
  hit_bound _ s goal excluded _ (trap_escape valid E β hβ s δ uphill) t

/-- A physical two-layout control attains the geometric bound. Every
proposal flips its single site. Occupying the site raises the energy by
exactly δ. No asymptotic or independent-trial approximation is used. -/
theorem one_site (β δ : ℝ) (hβ : 0≤β) (hδ : 0≤δ) (t : ℕ) :
    let E : Finset Unit→ℝ := fun u=>if ()∈u then δ else 0
    hit (chain (fun _=>True) E β) (fun u=>u≠∅) t ∅=1-(1-Real.exp (-β*δ))^t := by
  let E : Finset Unit→ℝ := fun u=>if ()∈u then δ else 0
  let K := chain (fun _=>True) E β
  change hit K (fun u=>u≠∅) t ∅=_
  rw [first_departure]
  have cap : Real.exp (-β*δ)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hδ)
  have coin : acceptance (fun _=>True) E β ∅ ()=Real.exp (-β*δ) := by
    simp [acceptance,E,toggle,min_eq_right cap,mul_nonneg hβ hδ]
  have row := escape_eq (fun _=>True) E β ∅
  have rate : escape K ∅=Real.exp (-β*δ) := by simpa [K,coin] using row
  unfold escape at rate
  rw [show K.prob ∅ ∅=1-Real.exp (-β*δ) by linarith]

end
end PhysicalPnp.DetectorPlacementMetropolis
