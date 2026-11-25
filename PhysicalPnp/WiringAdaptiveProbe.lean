import PhysicalPnp.WiringProbeDecisionRaw

/-! A single reprogrammable nine-valued port. Each installed setting makes one
scalar reading on the same binary file. The row count, rail, and physical data
addresses are public calibration. The copy permutation is unknown. -/
namespace PhysicalPnp.WiringAdaptiveProbe

open SharingCircle (Order Site data word)
open WiringProbeExchange

abbrev Digit := ZMod 9

structure Setting where
  weight : ℕ → Digit
  trial : ℕ → Digit

def read (s : Setting) (w : Word) : Option Digit := reply s.weight w s.trial

theorem canonical_parse (rail p : Order n) : HistoryCNF.parse (word rail p) =
    some ((SharingCircle.formula rail p).relabel (WiringNineReader.canonical n)) := by
  simp only [word,HistoryCNF.parse_serialize,SharingCircle.coded,Std.Sat.CNF.relabel_relabel]
  rfl

theorem read_word (s : Setting) (rail p : Order n) :
    read s (word rail p) = some (score rail p (fun i => s.weight i.val)
      (s.trial ∘ DecisionCapacity.address n)) :=
  reply_named rail p _ _ _ (canonical_parse rail p)

def tune (cap : n ≤ 9^k) (address : Fin n → ℕ) (c : Fin k) (v : Option (Fin n)) : Setting :=
  ⟨Recovery.numericDigits cap c,fun j => v.elim 0 (fun i => if j=address i then 1 else 0)⟩

/-- The ordered program holds one setting for every digit and destination,
with the first reading of each digit serving as its zero-trial baseline. -/
def schedule (cap : n ≤ 9^k) (address : Fin n → ℕ) (i : Fin (k*(n+1))) : Setting :=
  let cv : Fin k × Fin (n+1) := finProdFinEquiv.symm i
  tune cap address cv.1 (Fin.cases none some cv.2)

abbrev Record (n k : ℕ) := Vector (Option Digit) (k*(n+1))

/-- Materialize the chronological scalar record before any decoding. -/
def capture (cap : n ≤ 9^k) (address : Fin n → ℕ) (w : Word) : Record n k :=
  .ofFn (fun i => read (schedule cap address i) w)

theorem calls (cap : n ≤ 9^k) (address : Fin n → ℕ) (w : Word) :
    (capture cap address w).toArray.size = k*(n+1) := (capture cap address w).size_toArray

def atTrial (r : Record n k) (c : Fin k) (v : Option (Fin n)) : Option Digit :=
  r.get (finProdFinEquiv (c,v.elim 0 Fin.succ))

theorem capture_named (rail p : Order n) (name : Site n ↪ ℕ) (cap : n ≤ 9^k) {w : Word}
    (parsed : HistoryCNF.parse w = some ((SharingCircle.formula rail p).relabel name))
    (c : Fin k) (v : Option (Fin n)) :
    atTrial (capture cap (fun i => name (data i)) w) c v =
      some (Recovery.samples rail (Recovery.digits cap) p c v) := by
  have h := Recovery.rawSample_named rail p name (Recovery.numericDigits cap) parsed c v
  let z : Fin k × Fin (n+1) := (c,v.elim 0 Fin.succ)
  have get : atTrial (capture cap (fun i => name (data i)) w) c v =
      read (schedule cap (fun i => name (data i)) (finProdFinEquiv z)) w := by
    exact Vector.getElem_ofFn (f:=fun i => read (schedule cap (fun a => name (data a)) i) w) (finProdFinEquiv z).isLt
  rw [get]
  unfold schedule
  rw [Equiv.symm_apply_apply]
  change read (tune cap _ c (Fin.cases none some (v.elim 0 Fin.succ))) w = _
  cases v <;> simpa [read,tune,Recovery.rawSample,Recovery.numericDigits,Fin.isLt] using h

def observed (r : Record n k) (c : Fin k) (v : Option (Fin n)) : Digit :=
  (atTrial r c v).getD 0

theorem observed_named (rail p : Order n) (name : Site n ↪ ℕ) (cap : n ≤ 9^k) {w : Word}
    (parsed : HistoryCNF.parse w = some ((SharingCircle.formula rail p).relabel name)) :
    observed (capture cap (fun i => name (data i)) w) = Recovery.samples rail (Recovery.digits cap) p := by
  funext c v
  simp [observed,capture_named rail p name cap parsed]

theorem identify_named (rail p : Order n) (name : Site n ↪ ℕ) (cap : n ≤ 9^k) {w : Word}
    (parsed : HistoryCNF.parse w = some ((SharingCircle.formula rail p).relabel name)) (v : Fin n) :
    Recovery.source rail cap (observed (capture cap (fun i => name (data i)) w)) v =
      some (p.symm v) := by
  rw [observed_named rail p name cap parsed,Recovery.source_correct]

/-- Recover the inverse map from the stored record, then perform finite Boolean search. -/
def decideWord (rail : Order n) (cap : n ≤ 9^k) (address : Fin n → ℕ) (w : Word) : Option Bool :=
  let r := capture cap address w
  DecisionCapacity.decideSamples rail cap (observed r)

theorem decide_named (rail p : Order n) (name : Site n ↪ ℕ) (cap : n ≤ 9^k) {w : Word}
    (parsed : HistoryCNF.parse w = some ((SharingCircle.formula rail p).relabel name)) :
    decideWord rail cap (fun i => name (data i)) w = some true ↔ HistoryCNF.BinarySAT w := by
  rw [decideWord,observed_named rail p name cap parsed,DecisionCapacity.decide_samples_iff,
    SharingCircle.word_iff]
  constructor
  · rintro ⟨a,good⟩
    let full := Function.extend name (SharingCircle.lift a) (fun _ => false)
    have back : full ∘ name = SharingCircle.lift a :=
      funext (fun i => name.injective.extend_apply (SharingCircle.lift a) (fun _=>false) i)
    refine ⟨_,parsed,full,?_⟩
    rw [Std.Sat.CNF.eval_relabel,back,SharingCircle.eval_iff]
    exact SharingCircle.checks_lift a good
  · rintro ⟨F,h,a,good⟩
    obtain rfl := Option.some.inj (h.symm.trans parsed)
    rw [Std.Sat.CNF.eval_relabel,SharingCircle.eval_iff] at good
    exact ⟨_,SharingCircle.reduced_of_checks _ good⟩

theorem decide_word (rail p : Order n) (cap : n ≤ 9^k) :
    decideWord rail cap (DecisionCapacity.address n) (word rail p) = some true ↔
      HistoryCNF.BinarySAT (word rail p) :=
  decide_named rail p _ cap (canonical_parse rail p)

theorem decide_false_named (rail p : Order n) (name : Site n ↪ ℕ) (cap : n ≤ 9^k) {w : Word}
    (parsed : HistoryCNF.parse w = some ((SharingCircle.formula rail p).relabel name)) :
    decideWord rail cap (fun i => name (data i)) w = some false ↔ ¬HistoryCNF.BinarySAT w := by
  have total : (decideWord rail cap (fun i => name (data i)) w).isSome=true := by
    simp [decideWord,observed_named rail p name cap parsed,
      DecisionCapacity.decideSamples,Recovery.source_correct]
  have positive := decide_named rail p name cap parsed
  cases h : decideWord rail cap (fun i => name (data i)) w with
  | none => simp [h] at total
  | some b => cases b <;> simp_all

/-- Choose the number of digit settings directly from the public row count. -/
def automatic (rail : Order n) (address : Fin n → ℕ) (w : Word) : Option Bool :=
  decideWord rail (Nat.le_pow_clog (b:=9) (by decide) n) address w

theorem automatic_word (rail p : Order n) :
    automatic rail (DecisionCapacity.address n) (word rail p) = some true ↔
      HistoryCNF.BinarySAT (word rail p) := decide_word rail p _

end PhysicalPnp.WiringAdaptiveProbe
