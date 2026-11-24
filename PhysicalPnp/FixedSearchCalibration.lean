import PhysicalPnp.FixedSearchFailureRadius
import PhysicalPnp.FixedSearchPortLog

/-! Charge a common program and clock using the observed port record of
one six-bit calibration file. Its length determines the charge on every
other file, independently of the admissible fault history. -/
namespace PhysicalPnp.FixedSearch.ClockedDescription.Calibration

open PhysicalRace
open private attempt_summary from PhysicalPnp.FixedSearchPortLog
open private unit_parse unit_trial same_prediction from PhysicalPnp.FixedSearchCommonUnits
open private power_bound rank_upper from PhysicalPnp.FixedSearchClockedDescription
open private power_size_upper from PhysicalPnp.FixedSearchDelay
open private port_cost_le from PhysicalPnp.FixedSearchPortBudget
open private eval_grows from PhysicalPnp.BackgroundAdvice
open private length_segment from PhysicalPnp.Verification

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
private theorem clock_in_data (i u : ℕ) : (u+1)^2≤FixedProgram.Table.size (states i u) (2*depth u+1) := by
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

def imageBits (i u : ℕ) := 956*span i u

/-- Ports in the data part of the initial image. This closed arithmetic
expression can be evaluated without allocating the instruction rail. -/
def dataBits (i u : ℕ) := 956*FixedProgram.Table.size (states i u) (2*depth u+1)

theorem data_length (i u : ℕ) (q : Word) :
    (contents (segment (loaded i u q) 0 (FixedProgram.Table.size (states i u) (2*depth u+1)))).length=
      dataBits i u := by rw [contents_length,length_segment,dataBits]

theorem data_le_image (i u : ℕ) : dataBits i u ≤ imageBits i u := Nat.mul_le_mul_left _ (le_max_right ..)

theorem initial_length (i u : ℕ) (q : Word) :
    (contents (segment (loaded i u q) 0 (span i u))).length=imageBits i u := by
  rw [contents_length,length_segment,imageBits]

theorem data_bounds (i u : ℕ) (eligible : i≤u) :
    Nat.pair i u < dataBits i u ∧ 2^(code i u).length≤dataBits i u := by
  have room := (clock_in_data i u).trans (Nat.le_mul_of_pos_left _ (by decide : 0<956))
  have indexBound : Nat.pair i u<(u+1)^2 := by
    simpa only [max_eq_right eligible] using Nat.pair_lt_max_add_one_sq i u
  exact ⟨indexBound.trans_le room,(cost _ _ eligible).trans room⟩

theorem image_bounds (i u : ℕ) (eligible : i≤u) :
    Nat.pair i u < imageBits i u ∧ 2^(code i u).length ≤ imageBits i u :=
  ⟨(data_bounds i u eligible).1.trans_le (data_le_image i u),
    (data_bounds i u eligible).2.trans (data_le_image i u)⟩

theorem image_le_reference (b : Bench e s) (i u : ℕ) :
    imageBits i u≤bits b i u (Units.file true) := by
  rw [reference]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem description_fits (b : Bench e s) (i u : ℕ) (eligible : i≤u) :
    2^(code i u).length≤bits b i u (Units.file true) :=
  (image_bounds i u eligible).2.trans (image_le_reference b i u)

/-- One setting per cutoff, recovering a checked witness on every
satisfiable file in range within the specified polynomial setup price. -/
def CoversAt (e s : ℕ) (price : ℕ→ℕ→ℕ) : Prop := ∃r : Polynomial ℕ,∀N : ℕ,∃ i u : ℕ,i≤u ∧
    price i u≤r.eval N ∧
    ∀b : Bench e s,∀x : Word,x.length≤N → HistoryCNF.BinarySAT x → (attemptLog b i u x).1.isSome=true

/-- The price is the length of the port record on the six-bit reference. -/
def Covered (e s : ℕ) := CoversAt e s (fun i u=>bits (clean e s) i u (Units.file true))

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

/-- Every price between the description bound and the full reference
record has the same asymptotic covering power on this compiler. -/
theorem budget_iff (ok : e+s≤239) (price : ℕ→ℕ→ℕ)
    (lower : ∀ i u,i≤u → 2^(code i u).length≤price i u)
    (upper : ∀ i u,i≤u → price i u≤bits (clean e s) i u (Units.file true)) :
    CoversAt e s price ↔
    ∃k : ℕ,∀N : ℕ,N<FailureRadius.radius (k*(N+1).size) := by
  constructor
  · rintro ⟨r,cover⟩
    obtain ⟨k,cap⟩ := power_bound r
    refine ⟨k,fun N=>(cutoff _ _).mpr ?_⟩
    obtain ⟨i,u,listed,paid,works⟩ := cover N
    refine ⟨i,u,listed,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ?_,fun x fits yes=>?_⟩
    · calc
        2^(code i u).length ≤ _ := lower i u listed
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
    apply (upper i u listed).trans
    rw [reference,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,cost_eval]
    exact (port_cost_le listed later).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos N)))

/-- The whole observed calibration record may be used as the price. -/
theorem covered_iff (ok : e+s≤239) : Covered e s ↔
    ∃k : ℕ,∀N : ℕ,N<FailureRadius.radius (k*(N+1).size) :=
  budget_iff ok _ (description_fits (clean e s)) (fun _ _ _=>le_rfl)

/-- Charging only the width of the installed finite image gives exactly
the same existence of a polynomial common covering budget. -/
theorem installed_iff (ok : e+s≤239) : CoversAt e s imageBits ↔ Covered e s :=
  (budget_iff ok _ (fun i u listed=>(image_bounds i u listed).2)
    (fun i u _=>image_le_reference (clean e s) i u)).trans (covered_iff ok).symm

theorem data_iff (ok : e+s≤239) : CoversAt e s dataBits ↔ Covered e s :=
  (budget_iff ok _ (fun i u listed=>(data_bounds i u listed).2)
    (fun i u _=>(data_le_image i u).trans (image_le_reference (clean e s) i u))).trans (covered_iff ok).symm

/-- One may test the physical budget on the same six-bit file at every
cutoff. Each affordable program may fail on its own satisfiable input. -/
theorem separates (ok : e+s≤239) (obstruction : ¬Covered e s) : ¬PEqualsNP := by
  apply FailureRadius.separates
  have bad : ¬∃k : ℕ,∀N : ℕ,N<FailureRadius.radius (k*(N+1).size) :=
    fun h=>obstruction ((covered_iff ok).mpr h)
  push_neg at bad
  exact bad

theorem width_separates (ok : e+s≤239) (obstruction : ¬CoversAt e s imageBits) : ¬PEqualsNP :=
  separates ok (fun cover=>obstruction ((installed_iff ok).mpr cover))

/-- A different failing file and fault history may witness each
affordable setting, provided all the files fit the common cutoff. -/
theorem data_separates (ok : e+s≤239) (misses : ∀r : Polynomial ℕ,∃N : ℕ,
    ∀i u : ℕ,i≤u → dataBits i u≤r.eval N → ∃x : Word,x.length≤N ∧ HistoryCNF.BinarySAT x ∧
    ∃b : Bench e s,(attemptLog b i u x).1=none) : ¬PEqualsNP := by
  apply separates ok
  intro covered
  obtain ⟨r,works⟩ := (data_iff ok).mpr covered
  obtain ⟨N,fail⟩ := misses r
  obtain ⟨i,u,listed,within,all⟩ := works N
  obtain ⟨x,short,yes,b,miss⟩ := fail i u listed within
  have hit := all b x short yes
  simp [miss] at hit

theorem data_mono {i u j v : ℕ} (index : i≤j) (deadline : u≤v) : dataBits i u≤dataBits j v := by
  have prod : (u+1)*(i+5)≤(v+1)*(j+5) := Nat.mul_le_mul (by omega) (by omega)
  have state : states i u≤states j v := by
    unfold states
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have depthBound : 2*depth u+1≤2*depth v+1 := by unfold depth; omega
  unfold dataBits FixedProgram.Table.size
  gcongr

theorem unit_index (ok : e+s≤239) (b : Bool→Bench e s) (i u : ℕ) (listed : i≤u)
    (both : ∀v : Bool,(attemptLog (b v) i u (Units.file v)).1.isSome=true) :
    32768 ≤ i := by
  apply Nat.le_of_not_gt
  intro small
  have same := same_prediction i u small
  cases reply : Program.answer (catalog i) u (Units.question false) with
  | false =>
    have found := both false
    rw [answer ok _ _ _ listed,read_code i u listed,unit_trial,reply] at found
    contradiction
  | true =>
    have found := both true
    rw [answer ok _ _ _ listed,read_code i u listed,unit_trial,same.symm.trans reply] at found
    contradiction

/-- Every eligible setting that solves both six-bit units reserves this
many ports in the data image alone. The bound is a property of this
particular table spelling and compiler. -/
theorem unit_floor (ok : e+s≤239) (b : Bool→Bench e s) (i u : ℕ) (listed : i≤u)
    (both : ∀v : Bool,(attemptLog (b v) i u (Units.file v)).1.isSome=true) :
    2^193≤dataBits i u := by
  have indexBound := unit_index ok b i u listed both
  exact (show 2^193≤dataBits 32768 32768 by decide).trans (data_mono indexBound (indexBound.trans listed))

end PhysicalPnp.FixedSearch.ClockedDescription.Calibration
