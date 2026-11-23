import PhysicalPnp.ClausePairObservation
import PhysicalPnp.Gibbs

/-! Equilibrium frequencies on the eight states of one separately measured
proper ternary disjunction. A violating row has fugacity q and the seven
satisfying rows have weight one. -/
namespace PhysicalPnp.ClausePairFrequency
open ClauseLocalAffine (Bits)
open ClausePairObservation (triple signAt clauseAt)

def energy (s x : Bits 3) : ℕ := if triple s x then 0 else 1

def total (q : ℚ) (s : Bits 3) : ℚ := Gibbs.partition (energy s) q

private def weighted (q : ℚ) (s : Bits 3) (test : Bits 3→Bool) : ℚ :=
  ∑x : Bits 3, if test x then q^energy s x else 0

private def census (s : Bits 3) (test : Bits 3→Bool) (good : Bool) : ℕ :=
  ∑x : Bits 3, if test x=true ∧ triple s x=good then 1 else 0

private theorem weighted_eq (q : ℚ) (s : Bits 3) (test : Bits 3→Bool) :
    weighted q s test=(census s test true:ℚ)+(census s test false:ℚ)*q := by
  have split (x : Bits 3) : (if test x then q^energy s x else 0)=
      (if test x=true ∧ triple s x=true then (1:ℚ) else 0)+
      (if test x=true ∧ triple s x=false then (1:ℚ) else 0)*q := by
    cases ht : test x <;> cases hs : triple s x <;> simp [ht,hs,energy]
  simp only [weighted,split,Finset.sum_add_distrib,←Finset.sum_mul]
  simp [census]

private def siteTest (i : Fin 3) (b : Bool) (x : Bits 3) := x i==b

def siteMass (q : ℚ) (s : Bits 3) (i : Fin 3) (b : Bool) : ℚ := weighted q s (siteTest i b)

/-- Probability of the actual bit outcome b. -/
def frequency (q : ℚ) (s : Bits 3) (i : Fin 3) (b : Bool) := siteMass q s i b/total q s

private theorem counts : ∀s : Bits 3,
    census s (fun _=>true) true=7 ∧ census s (fun _=>true) false=1 := by decide +kernel

private theorem site_counts : ∀(s : Bits 3) (i : Fin 3) (b : Bool),
    census s (siteTest i b) true=(if b=s i then 4 else 3) ∧
    census s (siteTest i b) false=(if b=s i then 0 else 1) := by decide +kernel

theorem total_eq (q : ℚ) (s : Bits 3) : total q s=7+q := by
  change weighted q s (fun _=>true)=_
  rw [weighted_eq,(counts s).1,(counts s).2]
  norm_num

theorem site_mass (q : ℚ) (s : Bits 3) (i : Fin 3) (b : Bool) :
    siteMass q s i b=if b=s i then 4 else 3+q := by
  rw [siteMass,weighted_eq,(site_counts s i b).1,(site_counts s i b).2]
  split <;> norm_num

theorem frequency_eq (q : ℚ) (s : Bits 3) (i : Fin 3) (b : Bool) :
    frequency q s i b=(if b=s i then 4 else 3+q)/(7+q) := by rw [frequency,site_mass,total_eq]

theorem normalized (q : ℚ) (hot : 0≤q) (s : Bits 3) (i : Fin 3) :
    (∀b,0≤frequency q s i b) ∧ frequency q s i false+frequency q s i true=1 := by
  constructor
  · intro b
    rw [frequency_eq]
    split <;> positivity
  · have denom : (7:ℚ)+q≠0 := by positivity
    cases h : s i <;> simp [frequency_eq,h] <;> field_simp <;> ring

theorem gap (q : ℚ) (s : Bits 3) (i : Fin 3) :
    frequency q s i (s i)-frequency q s i (!(s i))=(1-q)/(7+q) := by
  cases h : s i <;> simp [frequency_eq,h,←sub_div] <;> ring

def margin (q : ℚ) : ℚ := (1-q)/(2*(7+q))

theorem margin_pos (q : ℚ) (hot : 0≤q) (signal : q<1) : 0<margin q :=
  div_pos (sub_pos.mpr signal) (by positivity)

theorem centered (q : ℚ) (hot : 0≤q) (s : Bits 3) (i : Fin 3) :
    frequency q s i true=1/2+(if s i then margin q else -margin q) := by
  have denom : (7:ℚ)+q≠0 := by positivity
  cases h : s i <;> simp [frequency_eq,h,margin] <;> field_simp <;> ring

/-- Decode from the probability of reading true, with a fixed tie choice. -/
def read (measured : ℚ) : Bool := decide (1/2<measured)

def decode (measured : Fin 3→ℚ) : Bits 3 := fun i=>read (measured i)

theorem read_correct (q : ℚ) (hot : 0≤q) (s : Bits 3) (i : Fin 3) (measured : ℚ)
    (precision : |measured-frequency q s i true|<margin q) : read measured=s i := by
  rw [centered q hot] at precision
  obtain ⟨lo,hi⟩ := abs_lt.mp precision
  cases h : s i <;> simp [h] at lo hi <;> simp [read] <;> linarith

theorem decode_correct (q : ℚ) (hot : 0≤q) (s : Bits 3) (measured : Fin 3→ℚ)
    (precision : ∀i,|measured i-frequency q s i true|<margin q) : decode measured=s :=
  funext (fun i=>read_correct q hot s i _ (precision i))

theorem midpoint (q : ℚ) (hot : 0≤q) (range : q≤1) (s : Bits 3) (i : Fin 3) :
    |(1:ℚ)/2-frequency q s i true|=margin q := by
  have nonneg : 0≤margin q := div_nonneg (sub_nonneg.mpr range) (by positivity)
  rw [centered q hot]
  cases s i <;> simp [abs_of_nonneg nonneg]

/-- At the closed error threshold the constant reading 1/2 fits every
possible sign vector, even for an arbitrary joint decoder. -/
theorem sharp (q : ℚ) (hot : 0≤q) (range : q≤1) (ε : ℚ) (over : margin q≤ε)
    (reader : (Fin 3→ℚ)→Bits 3) : ¬∀s m,(∀i,|m i-frequency q s i true|≤ε) → reader m=s := by
  intro succeeds
  have fits (s : Bits 3) := succeeds s (fun _=>1/2) (fun i=>(midpoint q hot range s i).le.trans over)
  exact Bool.noConfusion (congrFun ((fits (fun _=>false)).symm.trans (fits (fun _=>true))) 0)

theorem calibrated (s : Bits 3) (i : Fin 3) :
    frequency (3/4) s i (s i)=16/31 ∧ frequency (3/4) s i (!(s i))=15/31 ∧ margin (3/4)=1/62 := by
  cases h : s i <;> norm_num [frequency_eq,h,margin]

theorem erased (s : Bits 3) (i : Fin 3) (b : Bool) : frequency 1 s i b=1/2 := by
  by_cases e : b=s i <;> norm_num [frequency_eq,e]

theorem actual_energy (yes : Bool) (k : Fin 13) (x : Bits 11) :
    energy (signAt yes k) (fun i=>x (((clauseAt yes k)[i.val]?).map Prod.fst |>.getD 0))=
      HotReadout.violations [clauseAt yes k] x := by
  rw [energy,ClausePairObservation.actual]
  cases h : (clauseAt yes k).eval x <;> simp [HotReadout.violations,h]

/-- The last listed literal of the first right-hand clause carries the
difference between the two programs in the feasibility experiment. -/
theorem flag_sign : ∀yes : Bool, signAt yes 7 2=(!yes) := by decide +kernel

theorem matched : ClausePairObservation.view true=ClausePairObservation.view false ∧
    frequency (3/4) (signAt true 7) 2 true=15/31 ∧ frequency (3/4) (signAt false 7) 2 true=16/31 := by
  refine ⟨ClausePairObservation.view_eq,?_⟩
  norm_num [frequency_eq,flag_sign]

theorem distinguish (yes : Bool) (measured : ℚ)
    (precision : |measured-frequency (3/4) (signAt yes 7) 2 true|<1/62) : (!(read measured))=yes := by
  have ok := read_correct (3/4) (by norm_num) (signAt yes 7) 2 measured
    (by simpa only [(calibrated (signAt yes 7) 2).2.2] using precision)
  rw [ok,flag_sign,Bool.not_not]

end PhysicalPnp.ClausePairFrequency
