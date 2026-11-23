import PhysicalPnp.HistoryCNF
import PhysicalPnp.GroundCount
import PhysicalPnp.Precision

/-! A Boolean model for each accepting certificate, with its entire history fixed. -/

namespace PhysicalPnp.ParsimoniousCNF

open Std.Sat LocalCNF
open HistoryCNF (Var present dataBit cell active witness variableCount numbering)
open Thermal (Certificate word)

private def dataLocks (k w d : ℕ) : CNF (Var k w d) :=
  each fun i : Fin w => [[(present i, true), (dataBit i, false)]]

private def exclusive {k d : ℕ} (r : Fin (d+1)) (j : Fin (2*d+1)) : CNF (Grid k d) :=
  each fun u : Fin k => each fun v : Fin k =>
    if u < v then [[((r,j,u), false), ((r,j,v), false)]] else []

private def live {d : ℕ} (r : Fin (d+1)) (j : Fin (2*d+1)) : Bool :=
  decide (j.val + 2*r.val ≤ 2*d)

private def gridLocks (k d : ℕ) : CNF (Grid k d) :=
  each fun r : Fin (d+1) => each fun j : Fin (2*d+1) =>
    if live r j then exclusive r j else each fun u : Fin k => [[((r,j,u), false)]]

private def named (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    CNF (Var k w d) :=
  HistoryCNF.named D e x w d ++ dataLocks k w d ++ (gridLocks k d).relabel cell

/-- Retain the finite-numbered variables and original clauses, with canonical padding and labels. -/
def encode (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    CNF (Fin (variableCount k w d)) := (named D e x w d).relabel (numbering k w d)

private theorem data_spec (a : Var k w d → Bool) :
    (dataLocks k w d).eval a = true ↔
      ∀ i, a (present i) = false → a (dataBit i) = false := by
  simp only [dataLocks, eval_each, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
    CNF.Clause.eval_cons, CNF.Clause.eval_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
  apply forall_congr'
  intro i
  cases a (present i) <;> simp

private theorem exclusive_spec {a : Grid k d → Bool} {r : Fin (d+1)} {j : Fin (2*d+1)} :
    (exclusive r j).eval a = true ↔ ∀ u v, a (r,j,u) = true → a (r,j,v) = true → u = v := by
  simp only [exclusive, eval_each]
  constructor
  · intro ok u v hu hv
    rcases lt_trichotomy u v with lt|eq|gt
    · simpa [lt, hu, hv] using ok u v
    · exact eq
    · simpa [gt, hu, hv, ne_of_gt gt] using ok v u
  · intro ok u v
    by_cases lt : u < v
    · cases hu : a (r,j,u) <;> cases hv : a (r,j,v) <;> simp [lt, hu, hv]
      exact (lt.ne (ok u v hu hv)).elim
    · simp [lt]

private theorem grid_spec (a : Grid k d → Bool) :
    (gridLocks k d).eval a = true ↔ ∀ r j,
      (if live r j then ∀ u v, a (r,j,u) = true → a (r,j,v) = true → u = v
       else ∀ u, a (r,j,u) = false) := by
  simp only [gridLocks, eval_each]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro j
  cases h : live r j <;> simp [h, exclusive_spec]

private def masked {k d : ℕ} (a : Grid k d → Bool) (g : Grid k d) : Bool :=
  live g.1 g.2.1 && a g

private theorem masked_transitions {S : Type} {k d : ℕ} (e : S ≃ Fin k) (rule : Rule S)
    (a : Grid k d → Bool) (h : (transitions e rule d).eval a = true) :
    (transitions e rule d).eval (masked a) = true := by
  rw [eval_transitions] at h ⊢
  intro r j u v z hu hv hz
  simp only [masked, Bool.and_eq_true] at hu hv hz ⊢
  refine ⟨?_, h r j u v z hu.2 hv.2 hz.2⟩
  have budget := hz.1
  simp [live, col] at budget ⊢
  omega

private theorem masked_output {S : Type} {k d : ℕ} (e : S ≃ Fin k) (read : S → Bool)
    (a : Grid k d → Bool) :
    (outputPins e read d).eval (masked a) = true ↔ (outputPins e read d).eval a = true := by
  simp [eval_outputPins, masked, live]

private def fullData {w : ℕ} (c : Certificate w) (i : Fin w) : Bool :=
  if h : i.val < c.1.val then c.2 ⟨i.val,h⟩ else false

private theorem fullData_word (c : Certificate w) : witness c.1 (fullData c) = word c := by
  simp [witness, fullData, word]

/-- The unique assignment for the certificate, expressed with the named input and history tracks. -/
def assignment (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (d : ℕ)
    (c : Certificate w) : Var k w d → Bool :=
  Sum.elim (active c.1) (Sum.elim (fullData c)
    (masked (actual e D.tick (Verification.loadPair D x (word c)))))

private theorem assignment_named (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) {d : ℕ}
    (c : Certificate w) (yes : D.read (evolve D.tick (Verification.loadPair D x (word c)) d 0) = true) :
    (named D e x w d).eval (assignment D e x d c) = true := by
  let start := Verification.loadPair D x (word c)
  let a := assignment D e x d c
  have bits : a ∘ dataBit = fullData c := rfl
  have cells : a ∘ cell = masked (actual e D.tick start) := rfl
  change (named D e x w d).eval a = true
  simp only [named, CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel]
  refine ⟨⟨(HistoryCNF.named_history_iff D e x a).mpr ⟨c.1, rfl, ?_, ?_, ?_⟩,
    (data_spec a).mpr ?_⟩, (grid_spec _).mpr ?_⟩
  · rw [bits, fullData_word]
    intro j
    change masked (actual e D.tick start) (0,j,e (start ((j.val:ℤ)-d))) = true
    simp [masked, live, actual, evolve, Nat.le_of_lt_succ j.isLt]
  · rw [cells]
    exact masked_transitions e D.tick _ (actual_transitions e D.tick start)
  · rw [cells, masked_output, actual_output]
    exact yes
  · intro i
    change active c.1 i = false → fullData c i = false
    simp only [active, decide_eq_false_iff_not, fullData]
    exact fun h => dif_neg h
  · intro r j
    cases hl : live r j with
    | false => simp [a, assignment, cell, masked, hl, Function.comp_def]
    | true =>
      simp only [if_true, Bool.true_eq]
      intro u v hu hv
      change masked (actual e D.tick start) (r,j,u) = true at hu
      change masked (actual e D.tick start) (r,j,v) = true at hv
      simp [masked, hl, actual] at hu hv
      exact hu.trans hv.symm

private def fromTracks {w : ℕ} (len : Fin (w+1)) (bits : Fin w → Bool) : Certificate w :=
  ⟨len, fun i => bits (Fin.castLE (Nat.le_of_lt_succ len.isLt) i)⟩

private def prefixLength {w : ℕ} (flags : Fin w → Bool) : Fin (w+1) :=
  let entries := Finset.univ.filter (fun i => flags i = true)
  ⟨entries.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ entries)⟩

private theorem prefixLength_active {w : ℕ} (len : Fin (w+1)) : prefixLength (active len) = len := by
  apply Fin.ext
  change (Finset.univ.filter (fun i : Fin w => active len i = true)).card = len.val
  rw [← Fintype.card_subtype]
  let equiv : {i : Fin w // active len i = true} ≃ Fin len.val :=
    ⟨fun i => ⟨i.1.val, by simpa [active] using i.property⟩,
     fun i => ⟨i.castLE (Nat.le_of_lt_succ len.isLt), by simp [active]⟩,
     fun _ => rfl, fun _ => rfl⟩
  simpa using Fintype.card_congr equiv

/-- Read the prefix length and selected data bits. This function executes on any assignment. -/
def readCertificate (a : Var k w d → Bool) : Certificate w :=
  fromTracks (prefixLength (a ∘ present)) (a ∘ dataBit)

private theorem read_assignment (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (d : ℕ)
    (c : Certificate w) : readCertificate (assignment D e x d c) = c := by
  change fromTracks (prefixLength (active c.1)) (fullData c) = c
  rw [prefixLength_active]
  cases c
  simp [fromTracks, fullData]

private theorem grid_unique (D : LocalDevice) (e : D.State ≃ Fin k) (start : ℤ → D.State)
    (a : Grid k d → Bool) (initial : ∀ j : Fin (2*d+1), a (0,j,e (start ((j.val : ℤ)-d))) = true)
    (steps : (transitions e D.tick d).eval a = true) (locks : (gridLocks k d).eval a = true) :
    a = masked (actual e D.tick start) := by
  funext ⟨r,j,u⟩
  have atCell := (grid_spec a).mp locks r j
  cases hl : live r j with
  | false =>
    simpa [masked, hl] using (show ∀ u, a (r,j,u) = false by simpa [hl] using atCell) u
  | true =>
    let label := e (evolve D.tick start r.val ((j.val:ℤ)-d+r.val))
    have inside : j.val+2*r.val ≤ 2*d := by simpa [live] using hl
    have marked : a (r,j,label) = true :=
      forces_cell e D.tick start a initial steps r.val (Nat.le_of_lt_succ r.isLt) j.val inside
    have onlyOne : ∀ u v, a (r,j,u) = true → a (r,j,v) = true → u = v := by
      simpa [hl] using atCell
    change a (r,j,u) = (live r j && decide (u = label))
    by_cases eq : u = label
    · simpa [hl, eq] using marked
    · cases hu : a (r,j,u) with
      | false => simp [hl, eq]
      | true => exact (eq (onlyOne u label hu marked)).elim

private theorem decode_named (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word)
    (a : Var k w d → Bool) (satisfies : (named D e x w d).eval a = true) :
    a = assignment D e x d (readCertificate a) ∧
    D.read (evolve D.tick (Verification.loadPair D x (word (readCertificate a))) d 0) = true := by
  simp only [named, CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel] at satisfies
  obtain ⟨⟨old, hd⟩, hg⟩ := satisfies
  obtain ⟨len, flags, initial, steps, out⟩ := (HistoryCNF.named_history_iff D e x a).mp old
  let c := fromTracks len (a ∘ dataBit)
  have decoded : readCertificate a = c := by rw [readCertificate, flags, prefixLength_active]
  rw [decoded]
  let start := Verification.loadPair D x (word c)
  have correct := grid_unique D e start (a ∘ cell) initial steps hg
  refine ⟨funext fun v => ?_, forces_output e D.tick start D.read (a ∘ cell) initial steps out⟩
  rcases v with i | i | g
  · exact congrFun flags i
  · change (a (dataBit i)) = fullData c i
    by_cases liveBit : i.val < len.val
    · simp [c, fullData, fromTracks, liveBit]
    · have absent : a (present i) = false := by
        have bit := congrFun flags i
        simpa [Function.comp_def, active, liveBit] using bit
      simpa [c, fullData, fromTracks, liveBit] using (data_spec a).mp hd i absent
  · exact congrFun correct g

abbrev Models {v : ℕ} (f : CNF (Fin v)) := {a : Fin v → Bool // f.eval a = true}

abbrev ObservedCertificates (D : LocalDevice) (x : Word) (w d : ℕ) :=
  {c : Certificate w // D.read (evolve D.tick (Verification.loadPair D x (word c)) d 0) = true}

/-- Executable maps in both directions between full Boolean models and observed certificates. -/
def modelsEquiv (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    Models (encode D e x w d) ≃ ObservedCertificates D x w d where
  toFun a := ⟨readCertificate (a.val ∘ numbering k w d),
    (decode_named D e x _ (by simpa [encode] using a.property)).2⟩
  invFun c := ⟨assignment D e x d c.val ∘ (numbering k w d).symm, by
    simpa [encode, Function.comp_def] using assignment_named D e x c.val c.property⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    have same := (decode_named D e x _ (by simpa [encode] using a.property)).1
    simpa [Function.comp_def] using (congrFun same ((numbering k w d).symm i)).symm
  right_inv c := by
    apply Subtype.ext
    simpa [Function.comp_def] using read_assignment D e x d c.val

/-- The clock includes the time for the answer to return to the observer. -/
def verifierCNF (V : Machine) (x : Word) (w t : ℕ) :=
  encode V.device (HistoryCNF.siteIndex V) x w (t+t+1)

private theorem read_halt_iff (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (c : Certificate w) :
    V.device.read (evolve V.device.tick (Verification.loadPair V.device x (word c)) (t+t+1) 0) = true ↔
      (V.run (V.initial x (word c)) t).control = .halt true := by
  obtain ⟨b, hb⟩ := total (word c) (Thermal.word_bound c)
  rw [Verification.machine_load_pair]
  change (V.network (V.initial x (word c)) (t+t+1) 0).2 = true ↔ _
  rw [V.origin_output x (word c) t b hb, hb]
  simp

/-- Every accepting bounded word occurs once among all satisfying Boolean assignments. -/
def verifierModelsEquiv (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    Models (verifierCNF V x w t) ≃ Thermal.AcceptingCertificates V x w t :=
  (modelsEquiv V.device (HistoryCNF.siteIndex V) x w (t+t+1)).trans
    (Equiv.subtypeEquivRight (read_halt_iff V x w t total))

def modelsGroundEquiv (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    Models (verifierCNF V x w t) ≃ Thermal.Ground V x w (t+t+1) :=
  (verifierModelsEquiv V x w t total).trans (Thermal.groundEquiv V x w t total).symm

theorem model_count (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    Fintype.card (Models (verifierCNF V x w t)) = Fintype.card (Thermal.AcceptingCertificates V x w t) :=
  Fintype.card_congr (verifierModelsEquiv V x w t total)

theorem uniform_hit_rate (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    Precision.satRate (verifierCNF V x w t) =
      Fintype.card (Thermal.AcceptingCertificates V x w t) /
        (2 : ℝ) ^ variableCount (HistoryCNF.siteCount V) w (t+t+1) := by
  rw [← model_count V x w t total]
  simp [Precision.satRate, Models, Fintype.card_subtype]

/-- Independent full-assignment shots with an error of at most one third incur this tradeoff. -/
theorem shots_times_certificates (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    {shots : ℕ} (test : Precision.ShotTest shots) (no : test.accept 0 ≤ 1/3)
    (yes : 2/3 ≤ test.accept (Precision.satRate (verifierCNF V x w t))) :
    (2 : ℝ) ^ variableCount (HistoryCNF.siteCount V) w (t+t+1) ≤
      2 * shots * Fintype.card (Thermal.AcceptingCertificates V x w t) := by
  have h := test.shots_times_rate (Precision.satRate_mem _) no yes
  rw [uniform_hit_rate V x w t total, ← mul_div_assoc] at h
  have bound := (le_div_iff₀ (by positivity)).mp h
  linarith

/-- Padding an absorbing verifier changes the assignment hit rate by an exact power of two. -/
theorem clock_padding (V : Machine) (x : Word) (w t later : ℕ) (h : t ≤ later)
    (total : Thermal.TotalAt V x w t) :
    let v := fun p => variableCount (HistoryCNF.siteCount V) w (p+p+1)
    Precision.satRate (verifierCNF V x w later) * 2 ^ (v later-v t) =
      Precision.satRate (verifierCNF V x w t) := by
  let v := fun p => variableCount (HistoryCNF.siteCount V) w (p+p+1)
  have laterTotal : Thermal.TotalAt V x w later := by
    intro z hz
    obtain ⟨b, hb⟩ := total z hz
    exact ⟨b, V.halt_persists _ h hb⟩
  let same : Thermal.AcceptingCertificates V x w t ≃ Thermal.AcceptingCertificates V x w later :=
    Equiv.subtypeEquivRight fun c => by
      refine ⟨fun yes => V.halt_persists _ h yes, fun yes => ?_⟩
      obtain ⟨b, hb⟩ := total (word c) (Thermal.word_bound c)
      exact (V.halt_unique _ hb yes) ▸ hb
  have monotone : v t ≤ v later := by
    dsimp [v, variableCount]
    gcongr
  have powers : (2 : ℝ) ^ v later = 2 ^ v t * 2 ^ (v later-v t) := by
    rw [← pow_add, Nat.add_sub_of_le monotone]
  dsimp only
  rw [uniform_hit_rate V x w later laterTotal, uniform_hit_rate V x w t total,
    ← Fintype.card_congr same]
  change _ / (2 : ℝ) ^ v later * 2 ^ (v later-v t) = _ / (2 : ℝ) ^ v t
  rw [powers, ← div_div, div_mul_cancel₀ _ (by positivity)]

/-- A one-step, always-accepting machine for calibrating Boolean hit rates. -/
def alwaysYes : Machine where
  extraStates := 0
  workSymbols := 0
  transition _ symbol := ⟨.stay, .halt true, symbol⟩

theorem alwaysYes_rate (x : Word) (t : ℕ) (ht : 1 ≤ t) :
    Precision.satRate (verifierCNF alwaysYes x 0 t) =
      1 / (2 : ℝ) ^ variableCount (HistoryCNF.siteCount alwaysYes) 0 (t+t+1) := by
  have yes (z : Word) : (alwaysYes.run (alwaysYes.initial x z) t).control = .halt true :=
    alwaysYes.halt_persists _ ht rfl
  let all : Thermal.AcceptingCertificates alwaysYes x 0 t ≃ Certificate 0 :=
    ⟨Subtype.val, fun c => ⟨c, yes _⟩, fun _ => rfl, fun _ => rfl⟩
  have card := Thermal.certificate_count 0
  have one : Fintype.card (Certificate 0) = 1 := by omega
  rw [uniform_hit_rate alwaysYes x 0 t (fun z _ => ⟨true, yes z⟩), Fintype.card_congr all, one,
    Nat.cast_one]

/-- The same constant decision takes one step at both encoded deadlines. -/
theorem one_step_control (x : Word) :
    (alwaysYes.run (alwaysYes.initial x []) 1).control = .halt true ∧
    Precision.satRate (verifierCNF alwaysYes x 0 1) = 1 / (2 : ℝ)^896 ∧
    Precision.satRate (verifierCNF alwaysYes x 0 2) = 1 / (2 : ℝ)^2112 :=
  ⟨rfl, alwaysYes_rate x 1 (by decide), alwaysYes_rate x 2 (by decide)⟩

/-- Headers plus literal occurrences, counting every original and additional clause. -/
def recordBound (k w d : ℕ) :=
  HistoryCNF.recordBound k w d + w*3 + (d+1)*((2*d+1)*(k*(k*3)+k*2))

theorem encode_records (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    records (encode D e x w d) ≤ recordBound k w d := by
  have cert : records (dataLocks k w d) ≤ w*3 := records_each _ _ fun _ => Nat.le_refl _
  have grid : records (gridLocks k d) ≤ (d+1)*((2*d+1)*(k*(k*3)+k*2)) := by
    apply records_each
    intro r
    apply records_each
    intro j
    dsimp only
    cases hl : live r j with
    | true =>
      simp only [if_true, Bool.true_eq]
      apply Nat.le_add_right_of_le
      apply records_each
      intro u
      apply records_each
      intro v
      by_cases lt : u < v <;> simp [lt, records]
    | false =>
      simp only [Bool.false_eq_true, if_false]
      have cleared : records (each fun u : Fin k => [[((r,j,u), false)]]) ≤ k*2 := by
        apply records_each
        intro u
        rfl
      exact cleared.trans (Nat.le_add_left _ _)
  have old := HistoryCNF.encode_records D e x w d
  simp only [HistoryCNF.encode, records_relabel] at old
  simp only [encode, named, recordBound, records_relabel, records_append]
  exact Nat.add_le_add (Nat.add_le_add old cert) grid

noncomputable def recordPolynomial (k : ℕ) (s t : Polynomial ℕ) :=
  let a := Polynomial.C k
  HistoryCNF.recordPolynomial k s t + s*3 + (t+1)*((2*t+1)*(a*(a*3)+a*2))

/-- All three sizes are polynomial in the public input length for polynomial witness and time bounds. -/
theorem polynomial_size (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (s clock : Polynomial ℕ) :
    let n := x.length
    let f := encode D e x (s.eval n) (clock.eval n)
    let v := HistoryCNF.variablePolynomial k s clock
    let r := recordPolynomial k s clock
    f.length ≤ r.eval n ∧ (f.map List.length).sum ≤ r.eval n ∧
    (HistoryCNF.serialize f).length ≤ (1+(2*v+3)*r).eval n := by
  dsimp only
  let f := encode D e x (s.eval x.length) (clock.eval x.length)
  have limit : records f ≤ (recordPolynomial k s clock).eval x.length := by
    simpa [recordPolynomial, recordBound, HistoryCNF.recordPolynomial, HistoryCNF.recordBound] using
      encode_records D e x (s.eval x.length) (clock.eval x.length)
  let v := variableCount k (s.eval x.length) (clock.eval x.length)
  have bitcost := HistoryCNF.serialize_length f
  have indexcost : Nat.size v ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨(counts_le_records f).1.trans limit, (counts_le_records f).2.trans limit, ?_⟩
  apply bitcost.trans
  have estimate := Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 indexcost) 3) limit) 1
  simpa [v, variableCount, HistoryCNF.variablePolynomial] using estimate

theorem verifierCNF_sat_iff (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    (∃ a, (verifierCNF V x w t).eval a = true) ↔
      ∃ z : Word, z.length ≤ w ∧ (V.run (V.initial x z) t).control = .halt true := by
  let bij := verifierModelsEquiv V x w t total
  constructor
  · rintro ⟨a, yes⟩
    let c := bij ⟨a, yes⟩
    exact ⟨word c.val, Thermal.word_bound _, c.property⟩
  · rintro ⟨z, bound, yes⟩
    let c := Thermal.encodeWord z bound
    let a := bij.symm ⟨c, by simpa [c] using yes⟩
    exact ⟨a.val, a.property⟩

/-- For each language in NP, a fixed polynomial-size binary CNF family preserves the exact
certificate count of one verifier for that language. -/
theorem np_has_counted_cnf {L : Language} (hL : InNP L) :
    ∃ (V : Machine) (s p : Polynomial ℕ), ∀ x : Word,
      let n := x.length
      let w := s.eval n
      let t := p.eval n
      let f := verifierCNF V x w t
      let d := p+p+1
      let v := HistoryCNF.variablePolynomial (HistoryCNF.siteCount V) s d
      let r := recordPolynomial (HistoryCNF.siteCount V) s d
      L x = HistoryCNF.binarySATLanguage (HistoryCNF.serialize f) ∧
      Fintype.card (Models f) = Fintype.card (Thermal.AcceptingCertificates V x w t) ∧
      f.length ≤ r.eval n ∧ (f.map List.length).sum ≤ r.eval n ∧
      (HistoryCNF.serialize f).length ≤ (1+(2*v+3)*r).eval n := by
  obtain ⟨V,s,p,total,spec⟩ := hL
  refine ⟨V,s,p, fun x => ?_⟩
  dsimp only
  have correct := ((spec x).trans (verifierCNF_sat_iff V x _ _ (total x)).symm).trans
    ((HistoryCNF.serialize_sat_iff _).symm.trans (HistoryCNF.binarySATLanguage_correct _).symm)
  refine ⟨Bool.eq_iff_iff.mpr correct, model_count V x _ _ (total x), ?_⟩
  have size := polynomial_size V.device (HistoryCNF.siteIndex V) x s (p+p+1)
  dsimp only at size
  have deadline : (p+p+1).eval x.length = p.eval x.length+p.eval x.length+1 := by simp
  rw [deadline] at size
  exact size

end PhysicalPnp.ParsimoniousCNF
