import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! Exact frequencies on all pairs of physical spins determine every mean
of a pairwise classical Hamiltonian. A ground ensemble therefore constrains
the support of every law with the same frequencies. A quantum version of
this local-energy argument appears in Observation 1 of Chen, Ji, Zeng and
Zhou, *From ground states to local Hamiltonians*, Phys. Rev. A 86, 022339
(2012), https://doi.org/10.1103/PhysRevA.86.022339. -/
namespace PhysicalPnp.PairGroundIdentifiability

abbrev Bits (V : Type*) := V→Bool

structure Law (V : Type*) [Fintype V] [DecidableEq V] (K : Type := ℚ)
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  mass : Bits V→K
  nonneg : ∀x,0≤mass x
  total : ∑x,mass x=1

structure Term (V : Type*) (K : Type := ℚ) where
  first : V
  second : V
  table : Bool→Bool→K

variable {V : Type*} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Term.unary (i : V) (table : Bool→K) : Term V K := ⟨i,i,fun a _=>table a⟩

def Term.eval (t : Term V K) (x : Bits V) : K := t.table (x t.first) (x t.second)

def energy (c : K) : List (Term V K)→Bits V→K
  | [],_ => c
  | t::ts,x => t.eval x+energy c ts x

def Pairwise (H : Bits V→K) : Prop := ∃c ts,H=energy c ts

def Minimizes (H : Bits V→K) (x : Bits V) : Prop := ∀y,H x≤H y

variable [Fintype V] [DecidableEq V]

def Mean (μ : Law V K) (H : Bits V→K) : K := ∑x,μ.mass x*H x

def jointMass (p : Bits V→K) (i j : V) (a b : Bool) : K :=
  ∑x,if x i=a ∧ x j=b then p x else 0

def pairs (μ : Law V K) (i j : V) (a b : Bool) : K := jointMass μ.mass i j a b

def SamePairs (μ ν : Law V K) : Prop := ∀i j a b,pairs μ i j a b=pairs ν i j a b

def Ground (μ : Law V K) (H : Bits V→K) : Prop := ∀x,0<μ.mass x → Minimizes H x

def FullGround (μ : Law V K) (H : Bits V→K) : Prop := ∀x,0<μ.mass x ↔ Minimizes H x

theorem mean_term (μ : Law V K) (t : Term V K) :
    Mean μ t.eval=∑a,∑b,pairs μ t.first t.second a b*t.table a b := by
  let f (x : Bits V) (a b : Bool) := (if x t.first=a ∧ x t.second=b then μ.mass x else 0)*t.table a b
  have expand (x : Bits V) : μ.mass x*t.eval x=∑a,∑b,f x a b := by
    cases hi : x t.first <;> cases hj : x t.second <;> simp [Fintype.sum_bool,f,Term.eval,hi,hj]
  calc
    Mean μ t.eval=∑x,∑a,∑b,f x a b := Finset.sum_congr rfl (fun x _=>expand x)
    _=∑a,∑x,∑b,f x a b := Finset.sum_comm
    _=∑a,∑b,∑x,f x a b := Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _=_ := by simp only [f,pairs,jointMass,Finset.sum_mul]

theorem mean_eq (μ ν : Law V K) (H : Bits V→K) (locality : Pairwise H) (same : SamePairs μ ν) :
    Mean μ H=Mean ν H := by
  obtain ⟨c,ts,rfl⟩ := locality
  induction ts with
  | nil => simp [Mean,energy,←Finset.sum_mul,μ.total,ν.total]
  | cons t ts ih =>
    have one : Mean μ t.eval=Mean ν t.eval := by
      simp only [mean_term]
      exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>congrArg (·*t.table a b) (same _ _ a b)))
    simpa only [Mean,energy,mul_add,Finset.sum_add_distrib] using congrArg₂ (·+·) one ih

theorem mean_gap (μ : Law V K) (H : Bits V→K) (c : K) :
    Mean μ H-c=∑x,μ.mass x*(H x-c) := by
  simp only [Mean,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,μ.total,one_mul]

theorem ground_iff_mean (μ : Law V K) (H : Bits V→K) (x₀ : Bits V) (low : Minimizes H x₀) :
    Ground μ H ↔ Mean μ H=H x₀ := by
  constructor
  · intro ground
    apply sub_eq_zero.mp
    rw [mean_gap]
    apply Finset.sum_eq_zero
    intro x _
    by_cases empty : μ.mass x=0
    · simp [empty]
    · have pos := lt_of_le_of_ne (μ.nonneg x) (Ne.symm empty)
      have same := le_antisymm (ground x pos x₀) (low x)
      simp [same]
  · intro optimal x pos
    have sum_zero : ∑y,μ.mass y*(H y-H x₀)=0 := (mean_gap μ H _).symm.trans (sub_eq_zero.mpr optimal)
    have nonneg (y) := mul_nonneg (μ.nonneg y) (sub_nonneg.mpr (low y))
    have term := (Finset.sum_eq_zero_iff_of_nonneg (fun y _=>nonneg y)).mp sum_zero x (Finset.mem_univ x)
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp term).resolve_left (ne_of_gt pos))
    intro y
    exact eq.le.trans (low y)

theorem transfer_ground (μ ν : Law V K) (H : Bits V→K) (locality : Pairwise H)
    (same : SamePairs μ ν) (ground : Ground μ H) : Ground ν H := by
  obtain ⟨x,_,best⟩ := Finset.exists_min_image (Finset.univ : Finset (Bits V)) H Finset.univ_nonempty
  have low : Minimizes H x := fun y=>best y (Finset.mem_univ y)
  apply (ground_iff_mean ν H x low).mpr
  exact (mean_eq μ ν H locality same).symm.trans ((ground_iff_mean μ H x low).mp ground)

/-- Uniform over every Boolean configuration, including the single
configuration of the empty set of sites. -/
def uniform (V : Type*) [Fintype V] [DecidableEq V] (K : Type := ℚ)
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Law V K where
  mass _ := 1/(Fintype.card (Bits V):K)
  nonneg _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  total := by
    have card : (Fintype.card (Bits V):K)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [nsmul_eq_mul,card]

theorem uniform_pos (x : Bits V) : 0<(uniform V K).mass x := by
  exact div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)

theorem pair_sum (μ : Law V K) (i j : V) :
    pairs μ i j false false+pairs μ i j false true+pairs μ i j true false+pairs μ i j true true=1 := by
  rw [←μ.total]
  simp only [pairs,jointMass,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases x i <;> cases x j <;> simp

private def toggle (u : V) (x : Bits V) : Bits V := fun k=>if k=u then !(x k) else x k

private def swapBit (u : V) : Bits V ≃ Bits V :=
  let twice (x : Bits V) : toggle u (toggle u x)=x := by
    funext k
    by_cases h : k=u <;> simp [toggle,h]
  ⟨toggle u,toggle u,twice,twice⟩

private theorem uniform_toggle (u i j : V) (a b : Bool) :
    pairs (uniform V K) i j a b=pairs (uniform V K) i j (if i=u then !a else a) (if j=u then !b else b) := by
  let c : K := 1/(Fintype.card (Bits V):K)
  change (∑x : Bits V,if x i=a ∧ x j=b then c else 0)=_
  rw [←(swapBit u).sum_comp (fun x=>if x i=a ∧ x j=b then c else 0)]
  apply Finset.sum_congr rfl
  intro x _
  have coord (k : V) (r : Bool) : (toggle u x k=r) ↔ x k=(if k=u then !r else r) := by
    by_cases h : k=u
    · subst k
      cases hx : x u <;> cases r <;> simp [toggle,hx]
    · simp [toggle,h]
  simp only [swapBit,Equiv.coe_fn_mk,coord,c,uniform]

theorem uniform_pairs (i j : V) (a b : Bool) : pairs (uniform V K) i j a b=
    if i=j then (if a=b then 1/2 else 0) else 1/4 := by
  let μ := uniform V K
  have partition := pair_sum μ i j
  by_cases same : i=j
  · subst j
    rw [if_pos rfl]
    have missing (a b : Bool) (h : a≠b) : pairs μ i i a b=0 := by
      have impossible (x : Bits V) : ¬(x i=a ∧ x i=b) := fun k=>h (k.1.symm.trans k.2)
      simp [pairs,jointMass,impossible]
    have flip : pairs μ i i false false=pairs μ i i true true := by
      simpa only [if_pos rfl,Bool.not_false] using (uniform_toggle (K:=K) i i i false false)
    rw [missing false true (by decide),missing true false (by decide)] at partition
    change pairs μ i i a b=_
    cases a <;> cases b <;> simp <;> first | exact missing _ _ (by decide) | linarith only [partition,flip]
  · rw [if_neg same]
    have first (v) : pairs μ i j false v=pairs μ i j true v := by
      simpa [Ne.symm same] using (uniform_toggle (K:=K) i i j false v)
    have second : pairs μ i j false false=pairs μ i j false true := by
      simpa only [if_pos rfl,if_neg same,Bool.not_false] using (uniform_toggle (K:=K) j i j false false)
    change pairs μ i j a b=_
    cases a <;> cases b <;> linarith only [partition,first false,first true,second]

/-- Normalize unscaled weights once. -/
def normalize (p : Bits V→K) (nonneg : ∀x,0≤p x) (positive : 0<∑x,p x) : Law V K where
  mass x := p x/(∑y,p y)
  nonneg x := div_nonneg (nonneg x) positive.le
  total := by rw [←Finset.sum_div,div_self positive.ne']

theorem normalized_pairs (p : Bits V→K) (nonneg : ∀x,0≤p x) (positive : 0<∑x,p x)
    (i j : V) (a b : Bool) :
    pairs (normalize p nonneg positive) i j a b=jointMass p i j a b/(∑x,p x) := by
  simp only [pairs,jointMass,normalize,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hit : x i=a ∧ x j=b <;> simp [hit]

theorem uniform_rigidity (μ : Law V K) (H : Bits V→K) (locality : Pairwise H)
    (same : SamePairs μ (uniform V K)) (ground : Ground μ H) : ∀x y,H x=H y := by
  have every := transfer_ground μ (uniform V K) H locality same ground
  exact fun x y=>le_antisymm (every x (uniform_pos x) y) (every y (uniform_pos y) x)

theorem same_minimizers (μ ν : Law V K) (H J : Bits V→K) (hH : Pairwise H) (hJ : Pairwise J)
    (same : SamePairs μ ν) (hμ : FullGround μ H) (hν : FullGround ν J) :
    ∀x,Minimizes H x ↔ Minimizes J x := by
  have left := transfer_ground μ ν H hH same (fun x hx=>(hμ x).mp hx)
  have right := transfer_ground ν μ J hJ (fun i j a b=>(same i j a b).symm) (fun x hx=>(hν x).mp hx)
  exact fun x=>⟨fun h=>right x ((hμ x).mpr h),fun h=>left x ((hν x).mpr h)⟩

theorem uniform_pair_implication (p : Bits V→K) (nonneg : ∀x,0≤p x) (total : ∑x,p x=1)
    (H : Bits V→K) (locality : Pairwise H)
    (same : ∀i j a b,jointMass p i j a b=pairs (uniform V K) i j a b)
    (ground : ∀x,0<p x → Minimizes H x) : ∀x y,H x=H y :=
  uniform_rigidity ⟨p,nonneg,total⟩ H locality same ground

/-- The input can consist of arbitrary nonnegative weights together with
normalized local readouts in the usual one-half and one-quarter form. -/
theorem raw_uniform_rigidity (p : Bits V→K) (nonneg : ∀x,0≤p x) (positive : 0<∑x,p x)
    (H : Bits V→K) (locality : Pairwise H)
    (same : ∀i j a b,jointMass p i j a b/(∑x,p x)=if i=j then (if a=b then 1/2 else 0) else 1/4)
    (ground : ∀x,0<p x → Minimizes H x) : ∀x y,H x=H y := by
  apply uniform_rigidity (normalize p nonneg positive) H locality
  · intro i j a b
    rw [normalized_pairs,uniform_pairs,same]
  · intro x hx
    exact ground x ((div_pos_iff_of_pos_right positive).mp hx)

end PhysicalPnp.PairGroundIdentifiability
