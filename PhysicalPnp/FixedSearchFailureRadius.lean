import PhysicalPnp.FixedSearchCommonUnits
import PhysicalPnp.PaddedOracleCollapse

/-! The minimum input cutoff at which every clocked word of at most m bits
has its own checked counterexample. Two six-bit files determine the first
thirty values exactly, without enumerating a billion descriptions. -/
namespace PhysicalPnp.FixedSearch.ClockedDescription.FailureRadius

def Defeated (m N : ℕ) : Prop := ∀c : Word,c.length≤m →
  ∃x : Word,x.length≤N ∧ HistoryCNF.BinarySAT x ∧ decode c x=none

private theorem exists_cutoff (m : ℕ) : ∃N,Defeated m N := by
  let t := 2^(m+1)
  obtain ⟨d,a,v,_,small,yes,miss⟩ := Padded.linear_delay t
  refine ⟨200*(t+1),fun c short=>⟨Padded.file t a v,small,yes,?_⟩⟩
  cases out : decode c (Padded.file t a v) with
  | none => rfl
  | some w =>
    have early : 2^(c.length+1)≤t := Nat.pow_le_pow_right (by decide) (by omega)
    have later := persistent early _ (to_hit (c:=c) (x:=Padded.file t a v) (by simp [out]))
    simp [miss] at later

noncomputable def radius (m : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_cutoff m)

theorem radius_le (m N : ℕ) : radius m≤N ↔ Defeated m N := by
  classical
  constructor
  · intro within c short
    obtain ⟨x,fits,yes,miss⟩ := Nat.find_spec (exists_cutoff m) c short
    exact ⟨x,fits.trans within,yes,miss⟩
  · intro fail
    exact Nat.find_min' (exists_cutoff m) fail

/-- Exhaust both finite ranges, sharing the list of satisfiable inputs
across all program descriptions. -/
def test (m N : ℕ) : Bool :=
  let files := (PaddedOracle.witnesses N).filter HistoryCNF.binarySATLanguage
  (PaddedOracle.witnesses m).all fun c => files.any fun x => (decode c x).isNone

theorem test_iff (m N : ℕ) : test m N=true ↔ radius m≤N := by
  rw [radius_le]
  simp [test,Defeated,List.all_eq_true,List.any_eq_true,PaddedOracle.mem_witnesses,
    HistoryCNF.binarySATLanguage_correct,and_assoc]

theorem monotone : Monotone radius := by
  intro a b ab
  exact (radius_le a _).mpr (fun c short=>(radius_le b _).mp le_rfl c (short.trans ab))

/-- The radius is finite for each bit budget and eventually exceeds each
fixed input cutoff. The witness to the latter fact can be a long table. -/
theorem unbounded (N : ℕ) : ∃m,∀v,m≤v → N<radius v := by
  obtain ⟨c,covers⟩ := common_at_cutoff N
  refine ⟨c.length,fun v enough=>?_⟩
  by_contra! within
  obtain ⟨x,short,yes,miss⟩ := (radius_le v N).mp within c enough
  have hit := (covers x short).mpr yes
  simp [miss] at hit

theorem upper (j : ℕ) : radius (2*j+1)≤200*(2^(j+1)+1) := by
  let t := 2^(j+1)
  obtain ⟨x,_,short,yes,blocks⟩ := simultaneous_at_scale t
  refine (radius_le _ _).mpr (fun c small=>⟨x,short,yes,blocks c ?_⟩)
  have bits := Nat.pow_le_pow_right (by decide : 0<2) small
  calc
    80000*2^c.length ≤ 80000*2^(2*j+1) := Nat.mul_le_mul_left _ bits
    _ = (200*t)^2 := by
      dsimp [t]
      rw [show 2*j=j*2 by omega,pow_succ (2:ℕ) (j*2),pow_mul,pow_succ (2:ℕ) j]
      ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_succ t)) 2

/-- The empty program handles every satisfiable file strictly shorter
than six bits, because such a file cannot contain a literal. -/
private theorem short_hit (x : Word) (small : x.length<6) (yes : HistoryCNF.BinarySAT x) :
    (decode (code 0 0) x).isSome=true := by
  obtain ⟨p,parsed,v,good⟩ := (SpectralRawFormula.parse_sat x).mp yes
  obtain ⟨names,raw⟩ := SpectralRawFormula.parse_budget x p parsed
  have empty : p.names.length=0 := by
    by_cases nil : p.formula=[]
    · simpa [nil] using names
    · have nonempty := List.length_pos_iff.mpr nil
      omega
  have zero : List.finRange p.names.length=[] := List.eq_nil_of_length_eq_zero (by simpa using empty)
  rw [read_code _ _ le_rfl]
  exact (Disagreement.trial_iff _ parsed).mpr ⟨v,good,by simp [zero,Disagreement.questions]⟩

/-- The first cutoff is exactly six for the full range 0 ≤ m ≤ 29. -/
theorem first_thirty {m : ℕ} (within : m≤29) : radius m=6 := by
  apply Nat.le_antisymm
  · apply (radius_le _ _).mpr
    intro c small
    obtain ⟨b,yes,miss⟩ := Units.separate_and_common.2 c (small.trans within)
    exact ⟨Units.file b,(Units.separate_and_common.1 b).1.le,yes,miss⟩
  · by_contra! early
    have emptyCode : code 0 0=[] := by
      apply OracleCantorCode.index.injective
      change OracleCantorCode.rank (OracleCantorCode.unrank _)=_
      rw [OracleCantorCode.rank_unrank]; decide
    obtain ⟨x,small,yes,miss⟩ := (radius_le m _).mp le_rfl (code 0 0) (by simp [emptyCode])
    have hit := short_hit x (small.trans_lt early) yes
    simp [miss] at hit

/-- A sufficient condition stated solely as growth of a single sequence
of natural numbers defined by the specified physical search protocol. -/
theorem separates (slow : ∀k : ℕ, ∃N : ℕ,radius (k*(N+1).size)≤N) : ¬PEqualsNP :=
  separates_common (fun k=>by obtain ⟨N,bound⟩ := slow k; exact ⟨N,(radius_le _ _).mp bound⟩)

/-- The cutoff can be eliminated. The same separation test asks whether
the bit budget divided by the binary size of its radius is unbounded. -/
theorem growth_iff :
    (∀k : ℕ, ∃N : ℕ,radius (k*(N+1).size)≤N) ↔
    (∀k : ℕ, ∃m : ℕ,k*(radius m+1).size≤m) := by
  constructor
  · intro small k
    obtain ⟨N,within⟩ := small k
    exact ⟨_,Nat.mul_le_mul_left k (Nat.size_le_size (Nat.succ_le_succ within))⟩
  · intro slow k
    obtain ⟨m,bits⟩ := slow k
    exact ⟨radius m,monotone bits⟩

/-- Equality forces at least exponential growth at a fixed rescaling of
the description budget, uniformly at every dyadic input cutoff. -/
theorem exponential_of_equality (equal : PEqualsNP) :
    ∃k : ℕ,0<k ∧ ∀j : ℕ,2^j<radius (k*(j+2)) := by
  obtain ⟨M,p,k,covers⟩ := common_of_equality equal
  refine ⟨k+1,Nat.zero_lt_succ _,fun j=>?_⟩
  obtain ⟨short,works⟩ := covers (2^j)
  have bits : (2^j+1).size≤j+2 := by
    rw [Nat.size_le,pow_succ,pow_succ]
    have pos := Nat.two_pow_pos j
    omega
  by_contra! within
  obtain ⟨x,fits,yes,miss⟩ :=
    (radius_le _ _).mp within _ (short.trans (Nat.mul_le_mul (Nat.le_succ k) bits))
  have hit := (works x fits).mpr yes
  simp [miss] at hit

end PhysicalPnp.FixedSearch.ClockedDescription.FailureRadius
