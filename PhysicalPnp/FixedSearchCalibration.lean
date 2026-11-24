import PhysicalPnp.FixedSearchFailureRadius
import PhysicalPnp.FixedSearchPortLog

/-! Charge a common program and clock using the observed port record of
one six-bit calibration file. Its length determines the charge on every
other file, independently of the admissible fault history. -/
namespace PhysicalPnp.FixedSearch.ClockedDescription.Calibration

open PhysicalRace
open private attempt_summary from PhysicalPnp.FixedSearchPortLog
open private unit_parse from PhysicalPnp.FixedSearchCommonUnits
open private power_bound rank_upper from PhysicalPnp.FixedSearchClockedDescription
open private power_size_upper from PhysicalPnp.FixedSearchDelay
open private port_cost_le from PhysicalPnp.FixedSearchPortBudget
open private eval_grows from PhysicalPnp.BackgroundAdvice

/-- Actual binary port values logged by one timed guest on one raw file. -/
def bits (b : Bench e s) (i u : ℕ) (x : Word) :=
  (contents (attemptLog b i u x).2).length

def names (x : Word) := ((SpectralRawFormula.parse x).map fun p => p.names.length).getD 0

theorem length_exact (b : Bench e s) (i u : ℕ) (x : Word) :
    bits b i u x=names x*portCost i u := by
  have price := congrArg Prod.snd (attempt_summary b i u x)
  change 956*(attemptLog b i u x).2.length = _ at price
  rw [bits,contents_length,price]
  cases parsed : SpectralRawFormula.parse x <;> simp [names,attemptAt,parsed]

theorem reference (b : Bench e s) (i u : ℕ) : bits b i u (Units.file true)=portCost i u := by
  simp [length_exact,names,unit_parse]

/-- Even across two different allowed fault histories, one reference
measurement fixes the record length of every file for this program. -/
theorem from_one_file (b : Bench e s) (b' : Bench e' s') (i u : ℕ) (x : Word) :
    bits b i u x=names x*bits b' i u (Units.file true) := by rw [reference,length_exact]

theorem transfer_budget (b : Bench e s) (b' : Bench e' s') (i u : ℕ) {N B : ℕ}
    (paid : bits b' i u (Units.file true)≤B) (x : Word) (within : x.length≤N) :
    bits b i u x≤N*B := by
  rw [from_one_file b b']
  apply Nat.mul_le_mul _ paid
  cases h : SpectralRawFormula.parse x with
  | none => simp [names,h]
  | some p => simpa only [names,h,Option.map_some,Option.getD_some] using
      (SpectralRawFormula.parameter_bounds x p h).1.trans within

theorem answer (ok : e+s≤239) (b : Bench e s) (i u : ℕ) (eligible : i≤u) (x : Word) :
    (attemptLog b i u x).1=decode (code i u) x := by
  have out := congrArg Prod.fst (attempt_summary b i u x)
  change (attemptLog b i u x).1 = trial (ask b i u) x at out
  rw [read_code i u eligible]
  simpa only [show ask b i u=Program.answer (catalog i) u from funext (ask_eq ok b i u)] using out

/-- The finite prepared image alone contains at least one bank for
each of these squared clock slots under the specified compilation. -/
private theorem clock_in_image (i u : ℕ) : (u+1)^2≤span i u := by
  let K := states i u
  have state : u+1≤K := calc
    u+1 ≤ (u+1)*(i+5) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (u+1)*(i+5)+1+2+1 := by omega
    _ ≤ (4+(i+5))*_ := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ K := Nat.le_mul_of_pos_right _ (by decide)
  have pos : 0<K := by omega
  calc
    (u+1)^2 ≤ K^2 := Nat.pow_le_pow_left state 2
    _ = K*K := pow_two K
    _ ≤ K*(K*K) := Nat.le_mul_of_pos_left _ pos
    _ ≤ (K*(K*K))*K := Nat.le_mul_of_pos_right _ pos
    _ ≤ FixedProgram.Table.size K (2*depth u+1) := by unfold FixedProgram.Table.size; omega
    _ ≤ span i u := le_max_right ..

theorem description_fits (b : Bench e s) (i u : ℕ) (eligible : i≤u) :
    2^(code i u).length≤bits b i u (Units.file true) := by
  rw [reference]
  exact ((cost _ _ eligible).trans (clock_in_image i u)).trans
    ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by decide : 0<956)))

/-- One setting per cutoff, valid for every satisfiable file in range.
The polynomial port budget is imposed only on the six-bit reference file. -/
def Covered (e s : ℕ) : Prop := ∃r : Polynomial ℕ,∀N : ℕ,∃ i u : ℕ,i≤u ∧
    bits (clean e s) i u (Units.file true)≤r.eval N ∧
    ∀b : Bench e s,∀x : Word,x.length≤N → HistoryCNF.BinarySAT x → (attemptLog b i u x).1.isSome=true

private theorem time_bound (i u k N : ℕ) (short : (code i u).length≤k*(N+1).size) :
    u≤2*(2*(N+1))^k := by
  have rank := rank_upper (code i u)
  rw [show OracleCantorCode.rank (code i u)=Nat.pair i u from OracleCantorCode.rank_unrank _] at rank
  have before : u<2^((code i u).length+1) := (Nat.right_le_pair i u).trans_lt (by omega)
  calc
    u ≤ _ := before.le
    _ ≤ 2^(k*(N+1).size+1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ short)
    _ = 2*(2^(N+1).size)^k := by rw [pow_succ,←pow_mul,Nat.mul_comm k,Nat.mul_comm 2]
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (power_size_upper N) k)

private theorem cutoff (m N : ℕ) :
    N<FailureRadius.radius m ↔ ∃ i u : ℕ,i≤u ∧ (code i u).length≤m ∧
    ∀x : Word,x.length≤N → HistoryCNF.BinarySAT x → (decode (code i u) x).isSome=true := by
  classical
  constructor
  · intro past
    have success : ¬FailureRadius.Defeated m N :=
      fun all => (Nat.not_le.mpr past) ((FailureRadius.radius_le m N).mpr all)
    unfold FailureRadius.Defeated at success
    push_neg at success
    obtain ⟨c,short,all⟩ := success
    let z := (OracleCantorCode.rank c).unpair
    have spell : code z.1 z.2=c := by simp [code,z,Nat.pair_unpair,OracleCantorCode.unrank_rank]
    by_cases eligible : z.1≤z.2
    · refine ⟨z.1,z.2,eligible,spell ▸ short,fun x fits yes=>?_⟩
      simpa only [spell,Option.isSome_iff_ne_none] using all x fits yes
    · have empty : (code 0 0).length=0 := by
        simp [code,show Nat.pair 0 0=0 by decide,OracleCantorCode.unrank]
      refine ⟨0,0,le_rfl,by omega,fun x fits yes=>?_⟩
      have invalid : decode c x=none := if_neg eligible
      exact False.elim (all x fits yes invalid)
  · rintro ⟨i,u,_,short,works⟩
    apply Nat.lt_of_not_ge
    intro within
    obtain ⟨x,fits,yes,miss⟩ := (FailureRadius.radius_le m N).mp within (code i u) short
    have found := works x fits yes
    simp [miss] at found

/-- A polynomial budget for one calibration file per cutoff is exactly
as restrictive as a logarithmically short common clocked description. -/
theorem covered_iff (ok : e+s≤239) : Covered e s ↔
    ∃k : ℕ,∀N : ℕ,N<FailureRadius.radius (k*(N+1).size) := by
  constructor
  · rintro ⟨r,cover⟩
    obtain ⟨k,cap⟩ := power_bound r
    refine ⟨k,fun N=>(cutoff _ _).mpr ?_⟩
    obtain ⟨i,u,listed,paid,works⟩ := cover N
    refine ⟨i,u,listed,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ?_,fun x fits yes=>?_⟩
    · calc
        2^(code i u).length ≤ _ := description_fits (clean e s) i u listed
        _ ≤ _ := paid
        _ ≤ (N+2)^k := cap N
        _ ≤ (2^(N+1).size)^k := Nat.pow_le_pow_left (Nat.lt_size_self _) k
        _ = _ := by rw [←pow_mul,Nat.mul_comm k]
    · simpa only [answer ok _ _ _ listed] using works (clean e s) x fits yes
  · rintro ⟨k,short⟩
    let p : Polynomial ℕ := 2*(2*(Polynomial.X+1))^k
    refine ⟨(costPolynomial p).comp (Polynomial.X+1),fun N=>?_⟩
    obtain ⟨i,u,listed,small,works⟩ := (cutoff _ _).mp (short N)
    refine ⟨i,u,listed,?_,fun b x fits yes=>by rw [answer ok _ _ _ listed]; exact works x fits yes⟩
    have deadline : u≤p.eval N := by simpa [p] using time_bound i u k N small
    have later := deadline.trans (eval_grows p (Nat.le_succ N))
    rw [reference,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,cost_eval]
    exact (port_cost_le listed later).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos N)))

/-- One may test the physical budget on the same six-bit file at every
cutoff. Each affordable program may fail on its own satisfiable input. -/
theorem separates (ok : e+s≤239) (obstruction : ¬Covered e s) : ¬PEqualsNP := by
  apply FailureRadius.separates
  have bad : ¬∃k : ℕ,∀N : ℕ,N<FailureRadius.radius (k*(N+1).size) :=
    fun h=>obstruction ((covered_iff ok).mpr h)
  push_neg at bad
  exact bad

end PhysicalPnp.FixedSearch.ClockedDescription.Calibration
