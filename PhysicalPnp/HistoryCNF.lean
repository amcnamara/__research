import PhysicalPnp.LocalCNF
import PhysicalPnp.Verification
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Size
import Std.Sat.CNF.RelabelFin

/-! A clause generator for verifier histories with a symbolic, variable-length certificate. -/

namespace PhysicalPnp.HistoryCNF

open Std.Sat LocalCNF

/-- Two certificate tracks (present and data), then the clocked history grid. -/
abbrev Var (k w d : ℕ) := Fin w ⊕ Fin w ⊕ Grid k d

def variableCount (k w d : ℕ) := w + (w + (d+1) * ((2*d+1)*k))

def numbering (k w d : ℕ) : Var k w d ≃ Fin (variableCount k w d) :=
  let row := ((Equiv.refl (Fin (d+1))).prodCongr finProdFinEquiv).trans finProdFinEquiv
  let tail := ((Equiv.refl (Fin w)).sumCongr row).trans finSumFinEquiv
  ((Equiv.refl (Fin w)).sumCongr tail).trans finSumFinEquiv

def present (i : Fin w) : Var k w d := .inl i
def dataBit (i : Fin w) : Var k w d := .inr (.inl i)
def cell (v : Grid k d) : Var k w d := .inr (.inr v)

/-- An absent certificate entry forces the next one to be absent. -/
def boundary (k w d : ℕ) : CNF (Var k w d) :=
  each fun j : Fin (w-1) =>
    [[(present ⟨j.val+1, by have := j.isLt; omega⟩, false),
      (present ⟨j.val, by have := j.isLt; omega⟩, true)]]

private theorem eval_boundary (a : Var k w d → Bool) : (boundary k w d).eval a = true ↔
    ∀ j (hj : j+1 < w), a (present ⟨j+1,hj⟩) = true → a (present ⟨j, by omega⟩) = true := by
  simp [boundary]
  constructor
  · intro h j hj hnext
    exact (h ⟨j, by omega⟩).resolve_left (by simp [hnext])
  · intro h i
    have r := h i.val (by have := i.isLt; omega)
    cases hn : a (present ⟨i.val+1, by have := i.isLt; omega⟩) <;> simp_all

def active {w : ℕ} (len : Fin (w+1)) (i : Fin w) : Bool := decide (i.val < len.val)

private theorem boundary_has_length {w : ℕ} (flag : Fin w → Bool)
    (down : ∀ j (hj : j+1 < w), flag ⟨j+1,hj⟩ = true → flag ⟨j, by omega⟩ = true) :
    ∃ len : Fin (w+1), flag = active len := by
  let f (i : ℕ) := if h : i < w then flag ⟨i,h⟩ else false
  have ends : ∃ i, f i = false := ⟨w, by simp [f]⟩
  let stop := Nat.find ends
  have cap : stop ≤ w := Nat.find_min' ends (by simp [f])
  have after (j : ℕ) (hj : stop ≤ j) : f j = false := by
    induction j, hj using Nat.le_induction with
    | base => exact Nat.find_spec ends
    | succ j _ ih =>
      by_cases bound : j+1 < w
      · have hj : j < w := by omega
        have old : flag ⟨j,hj⟩ = false := by simpa [f, hj] using ih
        have step := down j bound
        cases hn : flag ⟨j+1,bound⟩ <;> simp_all [f]
      · simp [f, bound]
  refine ⟨⟨stop, by omega⟩, funext fun i => ?_⟩
  by_cases h : i.val < stop
  · have hf := Nat.find_min ends h
    simpa [f, i.isLt, active, h] using hf
  · simpa [active, h, f, i.isLt] using after i.val (by omega)

def witness {w : ℕ} (len : Fin (w+1)) (bits : Fin w → Bool) : Word :=
  List.ofFn fun i : Fin len.val => bits (Fin.castLE (by have := len.isLt; omega) i)

private theorem represent_word (z : Word) (hz : z.length ≤ w) :
    ∃ (len : Fin (w+1)) (bits : Fin w → Bool), witness len bits = z := by
  refine ⟨⟨z.length, by omega⟩, fun i => z[i.val]?.getD false, ?_⟩
  change (List.ofFn fun i : Fin z.length => z[i.val]?.getD false) = z
  simp [List.getElem?_eq_getElem]

private inductive Source (w : ℕ) where
  | fixed (m : Mark)
  | cert (i : Fin w)

/-- At each position the loader reads a public input mark or one certificate slot. -/
private def source (x : Word) (w : ℕ) (pos : ℤ) : Source w :=
  let pre := x.map Mark.bit ++ [.delimiter]
  if pos < 0 then .fixed .blank
  else if h : pos.toNat < pre.length then .fixed pre[pos.toNat]
  else if h : pos.toNat - pre.length < w then .cert ⟨_,h⟩
  else .fixed .blank

private def mark (flag bits : Fin w → Bool) : Source w → Mark
  | .fixed m => m
  | .cert i => if flag i then .bit (bits i) else .blank

private theorem source_layout (x : Word) (len : Fin (w+1)) (bits : Fin w → Bool) (pos : ℤ) :
    mark (active len) bits (source x w pos) = layout x (witness len bits) pos := by
  let pre := x.map Mark.bit ++ [.delimiter]
  change mark _ _ (if pos < 0 then .fixed .blank else if h : pos.toNat < pre.length then
    .fixed pre[pos.toNat] else if h : pos.toNat-pre.length < w then .cert ⟨pos.toNat-pre.length,h⟩
    else .fixed .blank) =
    (if pos < 0 then _ else (pre ++ (witness len bits).map Mark.bit)[pos.toNat]?.getD .blank)
  by_cases neg : pos < 0
  · simp [neg, mark]
  simp only [if_neg neg]
  by_cases before : pos.toNat < pre.length
  · simp [before, mark, List.getElem?_append_left before, List.getElem?_eq_getElem before]
  simp only [dif_neg before, List.getElem?_append_right (Nat.le_of_not_lt before), List.getElem?_map]
  by_cases inside : pos.toNat-pre.length < w
  · by_cases live : pos.toNat-pre.length < len.val <;>
      simp [inside, mark, active, witness, List.getElem?_ofFn, live]
  · have beyond : ¬ pos.toNat-pre.length < len.val := by have := len.isLt; omega
    simp [inside, mark, witness, List.getElem?_ofFn, beyond]

private def pin (e : S ≃ Fin k) (load : Mark → S) (j : Fin (2*d+1)) :
    Source w → CNF (Var k w d)
  | .fixed m => [[(cell (0,j,e (load m)), true)]]
  | .cert i =>
    [[(present i, true), (cell (0,j,e (load .blank)), true)],
     [(present i, false), (dataBit i, true), (cell (0,j,e (load (.bit false))), true)],
     [(present i, false), (dataBit i, false), (cell (0,j,e (load (.bit true))), true)]]

private theorem eval_pin (e : S ≃ Fin k) (load : Mark → S) (j : Fin (2*d+1))
    (v : Source w) (a : Var k w d → Bool) :
    (pin e load j v).eval a = true ↔
      a (cell (0,j,e (load (mark (a ∘ present) (a ∘ dataBit) v)))) = true := by
  cases v with
  | fixed m => simp [pin, mark]
  | cert i =>
    cases h : a (present i) <;> cases b : a (dataBit i) <;>
      simp [pin, mark, Function.comp_def, h, b]

private def top (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    CNF (Var k w d) :=
  each fun j : Fin (2*d+1) =>
    let pos : ℤ := (j.val : ℤ)-d
    pin e (D.load (decide (pos=0))) j (source x w pos)

private theorem top_spec (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word)
    (len : Fin (w+1)) (a : Var k w d → Bool) (flags : a ∘ present = active len) :
    (top D e x w d).eval a = true ↔ ∀ j : Fin (2*d+1),
      a (cell (0,j,e (Verification.loadPair D x (witness len (a ∘ dataBit)) ((j.val : ℤ)-d)))) = true := by
  simp [top, eval_pin, flags, source_layout, Verification.loadPair]

def named (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) : CNF (Var k w d) :=
  boundary k w d ++ top D e x w d ++ (transitions e D.tick d).relabel cell ++
    (outputPins e D.read d).relabel cell

/-- The generator writes ordinary finite-numbered clauses using the fixed device tables. -/
def encode (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    CNF (Fin (variableCount k w d)) := (named D e x w d).relabel (numbering k w d)

private def markIndex : Mark ≃ Fin 4 :=
  let tags : Mark ≃ Bool ⊕ Bool :=
    ⟨fun | .blank => .inl false | .delimiter => .inl true | .bit b => .inr b,
     fun | .inl false => .blank | .inl true => .delimiter | .inr b => .bit b,
     fun m => by cases m <;> rfl,
     fun s => by rcases s with (_ | _) <;> rename_i b <;> cases b <;> rfl⟩
  tags.trans ((finTwoEquiv.symm.sumCongr finTwoEquiv.symm).trans finSumFinEquiv)

private def controlIndex (q : ℕ) : Control q ≃ Fin ((q+1)+2) :=
  let tags : Control q ≃ Fin (q+1) ⊕ Bool :=
    ⟨fun | .live i => .inl i | .halt b => .inr b, Sum.elim Control.live Control.halt,
     fun s => by cases s <;> rfl, fun s => by cases s <;> rfl⟩
  tags.trans (((Equiv.refl _).sumCongr finTwoEquiv.symm).trans finSumFinEquiv)

def siteCount (V : Machine) := ((4+V.workSymbols)*(((V.extraStates+1)+2)+1))*2

/-- An executable numbering of the alphabet of every verifier device. -/
def siteIndex (V : Machine) : V.device.State ≃ Fin (siteCount V) :=
  let symbol := (markIndex.sumCongr (Equiv.refl (Fin V.workSymbols))).trans finSumFinEquiv
  let head := (controlIndex V.extraStates).optionCongr.trans (finSuccEquiv _).symm
  let cellIndex := (symbol.prodCongr head).trans finProdFinEquiv
  (cellIndex.prodCongr finTwoEquiv.symm).trans finProdFinEquiv

/-- The caller supplies a machine, public input, witness bound and verifier runtime.
The relay receives the answer at time `2*runtime+1`. -/
def verifierCNF (V : Machine) (x : Word) (w runtime : ℕ) :=
  encode V.device (siteIndex V) x w (runtime+runtime+1)

private theorem named_spec (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word)
    (a : Var k w d → Bool) : (named D e x w d).eval a = true ↔
      (boundary k w d).eval a = true ∧ (top D e x w d).eval a = true ∧
      (transitions e D.tick d).eval (a ∘ cell) = true ∧ (outputPins e D.read d).eval (a ∘ cell) = true := by
  simp [named, and_assoc]

/-- Assignment-level interface to the concrete history clauses and certificate boundary. -/
theorem named_history_iff (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word)
    (a : Var k w d → Bool) : (named D e x w d).eval a = true ↔
    ∃ len : Fin (w+1), a ∘ present = active len ∧
      (∀ j : Fin (2*d+1), a (cell (0,j,e (Verification.loadPair D x
        (witness len (a ∘ dataBit)) ((j.val : ℤ)-d)))) = true) ∧
      (transitions e D.tick d).eval (a ∘ cell) = true ∧
      (outputPins e D.read d).eval (a ∘ cell) = true := by
  rw [named_spec]
  constructor
  · rintro ⟨edge, pins, steps, out⟩
    obtain ⟨len, flags⟩ := boundary_has_length (a ∘ present) ((eval_boundary a).mp edge)
    exact ⟨len, flags, (top_spec D e x len a flags).mp pins, steps, out⟩
  · rintro ⟨len, flags, pins, steps, out⟩
    refine ⟨(eval_boundary a).mpr ?_, (top_spec D e x len a flags).mpr pins, steps, out⟩
    intro j hj
    change (a ∘ present) _ = true → (a ∘ present) _ = true
    rw [flags]
    simp only [active, decide_eq_true_eq]
    omega

private theorem sat_relabel {α β : Type} (f : CNF α) (e : α ≃ β) :
    (∃ b, (f.relabel e).eval b = true) ↔ ∃ a, f.eval a = true := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b ∘ e, by simpa using hb⟩
  · rintro ⟨a, ha⟩
    exact ⟨a ∘ e.symm, by simpa [Function.comp_def] using ha⟩

theorem encode_sat_iff (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    (∃ a, (encode D e x w d).eval a = true) ↔ ∃ z : Word, z.length ≤ w ∧
      D.read (evolve D.tick (Verification.loadPair D x z) d 0) = true := by
  rw [encode, sat_relabel]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨len, _, pins, steps, out⟩ := (named_history_iff D e x a).mp ha
    let z := witness len (a ∘ dataBit)
    have len_ok : z.length ≤ w := by simp [z, witness]; have := len.isLt; omega
    exact ⟨z, len_ok, forces_output e D.tick (Verification.loadPair D x z) D.read (a ∘ cell)
      pins steps out⟩
  · rintro ⟨z, hz, accepts⟩
    obtain ⟨len, bits, rfl⟩ := represent_word z hz
    let start := Verification.loadPair D x (witness len bits)
    let a : Var k w d → Bool := Sum.elim (active len) (Sum.elim bits (actual e D.tick start))
    refine ⟨a, (named_history_iff D e x a).mpr ⟨len, rfl, ?_,
      actual_transitions e D.tick start, (actual_output e D.tick start D.read).mpr accepts⟩⟩
    intro j
    change actual e D.tick start (0,j,e (start ((j.val : ℤ)-d))) = true
    simp [actual, evolve]

theorem verifierCNF_sat_iff (V : Machine) (x : Word) (w runtime : ℕ)
    (total : ∀ z : Word, z.length ≤ w →
      ∃ b, (V.run (V.initial x z) runtime).control = .halt b) :
    (∃ a, (verifierCNF V x w runtime).eval a = true) ↔ ∃ z : Word, z.length ≤ w ∧
      (V.run (V.initial x z) runtime).control = .halt true := by
  rw [verifierCNF, encode_sat_iff]
  constructor
  · rintro ⟨z,hz,read⟩
    obtain ⟨b,hb⟩ := total z hz
    rw [Verification.machine_load_pair] at read
    have yes : b = true := (V.origin_output x z runtime b hb).symm.trans read
    exact ⟨z,hz,yes ▸ hb⟩
  · rintro ⟨z,hz,hb⟩
    refine ⟨z,hz,?_⟩
    rw [Verification.machine_load_pair]
    exact V.origin_output x z runtime true hb

/-- A structural bound on the sum of clause headers and literal occurrences. -/
def recordBound (k w d : ℕ) := w*3 + (2*d+1)*11 +
  d*((2*d+1)*(k*(k*(k*5)))) + k*2

theorem encode_records (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    records (encode D e x w d) ≤ recordBound k w d := by
  have boundary_cost : records (boundary k w d) ≤ w*3 := by
    apply Nat.le_trans (records_each _ 3 ?_) (Nat.mul_le_mul_right 3 (Nat.sub_le w 1))
    intro j
    rfl
  have top_cost : records (top D e x w d) ≤ (2*d+1)*11 := by
    apply records_each
    intro j
    dsimp only
    cases source x w ((j.val : ℤ)-d) <;> simp [pin, records]
  simp only [encode, named, records_relabel, records_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add boundary_cost top_cost)
    (transition_records e D.tick d)) (output_records e D.read d)

noncomputable def variablePolynomial (k : ℕ) (s t : Polynomial ℕ) :=
  s + (s + (t+1)*((2*t+1)*Polynomial.C k))

noncomputable def recordPolynomial (k : ℕ) (s t : Polynomial ℕ) :=
  s*3 + (2*t+1)*11 + t*((2*t+1)*(Polynomial.C k*(Polynomial.C k*(Polynomial.C k*5)))) +
    Polynomial.C k*2

/-- Every NP language has one verifier, numbering and pair of resource polynomials.
For each input the generated finite CNF is satisfiable exactly on yes instances. -/
theorem np_has_cnf {L : Language} (hL : InNP L) :
    ∃ (V : Machine) (k : ℕ) (e : V.device.State ≃ Fin k) (s t : Polynomial ℕ), ∀ x : Word,
      let w := s.eval x.length
      let d := t.eval x.length
      let f := encode V.device e x w d
      (L x = true ↔ ∃ a, f.eval a = true) ∧
      variableCount k w d = (variablePolynomial k s t).eval x.length ∧
      f.length ≤ (recordPolynomial k s t).eval x.length ∧
      (f.map List.length).sum ≤ (recordPolynomial k s t).eval x.length := by
  obtain ⟨V, s, t, h⟩ := Verification.np_has_local_histories hL
  let k := siteCount V
  let e := siteIndex V
  refine ⟨V, k, e, s, t, fun x => ?_⟩
  dsimp only
  refine ⟨?_, by simp [variableCount, variablePolynomial], ?_⟩
  · rw [h x, encode_sat_iff]
    exact exists_congr fun z => and_congr_right fun _ => Verification.checked_observation_iff
      V.signalRule (Verification.loadPair V.device x z) V.device.read (t.eval x.length) 0 true
  · have bounds := counts_le_records (encode V.device e x (s.eval x.length) (t.eval x.length))
    have records_ok := encode_records V.device e x (s.eval x.length) (t.eval x.length)
    simpa [recordPolynomial, recordBound] using
      And.intro (bounds.1.trans records_ok) (bounds.2.trans records_ok)

/-! Serialize the finite clauses into one fixed binary SAT language. Each list
uses false for its end and true before each entry. Literal indices use their
ordinary binary digits, with the same list framing. -/

private def frame (emit : α → Word) : List α → Word
  | [] => [false]
  | h :: t => true :: (emit h ++ frame emit t)

private abbrev Reader (α : Type) := Word → Option (α × Word)

private def unframeFuel (read : Reader α) : ℕ → Reader (List α)
  | 0, _ | _, [] => none
  | _+1, false :: tail => some ([],tail)
  | fuel+1, true :: tail => do
    let (x,more) ← read tail
    let (xs,rest) ← unframeFuel read fuel more
    return (x::xs,rest)

private def unframe (read : Reader α) (bs : Word) := unframeFuel read bs.length bs

private theorem unframe_frame (emit : α → Word) (read : Reader α)
    (correct : ∀ x u, read (emit x ++ u) = some (x,u)) (xs : List α) (u : Word) :
    unframe read (frame emit xs ++ u) = some (xs,u) := by
  have enough (ys : List α) : ys.length < (frame emit ys).length := by
    induction ys with
    | nil => simp [frame]
    | cons y ys ih => simp [frame]; omega
  have restore (ys : List α) (fuel : ℕ) (h : ys.length < fuel) :
      unframeFuel read fuel (frame emit ys ++ u) = some (ys,u) := by
    induction ys generalizing fuel with
    | nil => cases fuel <;> simp_all [frame, unframeFuel]
    | cons y ys ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [frame, List.cons_append, List.append_assoc, unframeFuel, correct]
        simp [ih fuel (by simp at h; omega)]
  exact restore xs _ (by simp; have := enough xs; omega)

private def emitLiteral (lit : ℕ × Bool) : Word :=
  lit.2 :: frame (fun b => [b]) lit.1.bits

private def readBit : Reader Bool
  | [] => none
  | b::rest => some (b,rest)

private def readLiteral : Reader (ℕ × Bool)
  | [] => none
  | sign::bs => do
    let (digits,rest) ← unframe readBit bs
    return ((digits.foldr Nat.bit 0,sign),rest)

private theorem read_emit_literal (lit : ℕ × Bool) (u : Word) :
    readLiteral (emitLiteral lit ++ u) = some (lit,u) := by
  rcases lit with ⟨m,b⟩
  have restore (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
    induction n using Nat.binaryRec' with
    | z => simp
    | f b n h ih => simp [Nat.bits_append_bit n b h, ih]
  simp [readLiteral, emitLiteral, unframe_frame (fun x => [x]) readBit (fun _ _ => rfl), restore]

private def emitFormula (f : CNF ℕ) : Word := frame (frame emitLiteral) f

def serialize (f : CNF (Fin v)) : Word := emitFormula (f.relabel Fin.val)

def parse (bs : Word) : Option (CNF ℕ) := match unframe (unframe readLiteral) bs with
  | some (f,[]) => some f
  | _ => none

theorem parse_serialize (f : CNF (Fin v)) : parse (serialize f) = some (f.relabel Fin.val) := by
  have dec := unframe_frame (frame emitLiteral) (unframe readLiteral)
    (unframe_frame _ _ read_emit_literal) (f.relabel Fin.val) []
  simp only [List.append_nil] at dec
  simp [serialize, parse, emitFormula, dec]

/-- The same language of binary strings for every verifier and input length. -/
def BinarySAT (x : Word) : Prop :=
  ∃ f : CNF ℕ, parse x = some f ∧ ∃ a, f.eval a = true

/-- An exhaustive Boolean reference decider for the binary target. -/
def binarySATLanguage (x : Word) : Bool := match parse x with
  | none => false
  | some f => decide (∃ a, f.relabelFin.eval a = true)

theorem binarySATLanguage_correct (x : Word) : binarySATLanguage x = true ↔ BinarySAT x := by
  unfold binarySATLanguage BinarySAT
  cases hx : parse x with
  | none => simp
  | some f =>
    simp only [decide_eq_true_eq, Option.some.injEq, exists_eq_left']
    apply not_iff_not.mp
    simpa [CNF.Unsat] using (CNF.unsat_relabelFin (f := f))

theorem serialize_sat_iff (f : CNF (Fin v)) : BinarySAT (serialize f) ↔ ∃ a, f.eval a = true := by
  constructor
  · rintro ⟨g,hg,a,ha⟩
    rw [parse_serialize, Option.some.injEq] at hg
    exact ⟨a ∘ Fin.val, by simpa [← hg] using ha⟩
  · rintro ⟨a,ha⟩
    let extend (i : ℕ) := if h : i < v then a ⟨i,h⟩ else false
    refine ⟨f.relabel Fin.val, parse_serialize f, extend, ?_⟩
    simpa [Function.comp_def, extend] using ha

private theorem framed_bits_length (bs : Word) :
    (frame (fun b => [b]) bs).length = 2*bs.length+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [frame, ih, Nat.mul_add]

private theorem clause_bits_bound (c : CNF.Clause (Fin v)) :
    (frame emitLiteral (c.relabel Fin.val)).length ≤ 1 + (2*v.size+3)*c.length := by
  induction c with
  | nil => simp [frame, CNF.Clause.relabel]
  | cons l ls ih =>
    have bound := Nat.size_le_size l.1.isLt.le
    change (true :: (emitLiteral (l.1.val,l.2) ++ frame emitLiteral (CNF.Clause.relabel Fin.val ls))).length ≤ _
    simp only [emitLiteral, List.length_cons, List.length_append, framed_bits_length,
      Nat.size_eq_bits_len, Nat.mul_succ]
    omega

/-- A length bound in actual bits, including signs, binary indices and list framing. -/
theorem serialize_length (f : CNF (Fin v)) :
    (serialize f).length ≤ 1 + (2*v.size+3)*records f := by
  induction f with
  | nil => simp [serialize, emitFormula, frame, records]
  | cons c cs ih =>
    have csize := clause_bits_bound c
    change (true :: (frame emitLiteral (c.relabel Fin.val) ++ serialize cs)).length ≤
      1 + (2*v.size+3)*(1+c.length+records cs)
    simp only [List.length_cons, List.length_append, Nat.mul_add, Nat.mul_one]
    omega

noncomputable def bitPolynomial (k : ℕ) (s t : Polynomial ℕ) :=
  1 + (2*variablePolynomial k s t+3)*recordPolynomial k s t

/-- Polynomial-size binary output and exact membership in one fixed target language.
The conclusion measures the generated word. -/
theorem np_has_binary_cnf {L : Language} (hL : InNP L) :
    ∃ (V : Machine) (k : ℕ) (e : V.device.State ≃ Fin k) (s t : Polynomial ℕ), ∀ x : Word,
      let f := encode V.device e x (s.eval x.length) (t.eval x.length)
      L x = binarySATLanguage (serialize f) ∧ (serialize f).length ≤ (bitPolynomial k s t).eval x.length := by
  obtain ⟨V,k,e,s,t,h⟩ := np_has_cnf hL
  refine ⟨V,k,e,s,t, fun x => ?_⟩
  let w := s.eval x.length
  let d := t.eval x.length
  let f := encode V.device e x w d
  have yes := ((h x).1.trans (serialize_sat_iff _).symm).trans (binarySATLanguage_correct _).symm
  refine ⟨Bool.eq_iff_iff.mpr yes, (serialize_length f).trans ?_⟩
  have names : (variableCount k w d).size ≤ variableCount k w d :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  have estimate := Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 names) 3) (encode_records V.device e x w d)) 1
  simpa [w, d, bitPolynomial, variablePolynomial, recordPolynomial, variableCount, recordBound] using estimate

end PhysicalPnp.HistoryCNF
