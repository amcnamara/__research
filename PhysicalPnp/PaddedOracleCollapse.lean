import PhysicalPnp.PaddedOracleAddress
import PhysicalPnp.UniqueProbeTranscriptCore

/-! One fixed oracle can answer all the bounded existential questions
of an indexed family, even when its verifiers consult that very oracle.
Answers at a request address use only strictly shorter memory words.
The price of constructing this mathematical oracle is outside the
one-query reader's clock. -/
namespace PhysicalPnp.PaddedOracle

open UniqueProbeTranscript (Tree)

abbrev Memory := Word → Bool
abbrev Verifiers := ℕ → Word → Word → Tree Word Bool

def witnesses : ℕ → List Word
  | 0 => [[]]
  | k+1 => [] :: (witnesses k).flatMap (fun w => [false::w,true::w])

theorem mem_witnesses (k : ℕ) (w : Word) : w ∈ witnesses k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero => cases w <;> simp [witnesses]
  | succ k ih =>
    cases w with
    | nil => simp [witnesses]
    | cons b w => cases b <;> simp [witnesses, List.mem_flatMap, ih]

def accept (V : Verifiers) (cert : Budgets) (i : ℕ) (x : Word) (O : Memory) : Bool :=
  (witnesses ((cert i).eval x.length)).any (fun w => (V i x w).run O)

theorem accept_iff (V : Verifiers) (s : Budgets) (i : ℕ) (x : Word) (O : Memory) :
    accept V s i x O = true ↔ ∃ w : Word, w.length ≤ (s i).eval x.length ∧ (V i x w).run O = true := by
  simp [accept, List.any_eq_true, mem_witnesses]

def cut (cap : ℕ) (O : Memory) (w : Word) : Bool := if w.length ≤ cap then O w else false

/-- Evaluate the length recursion using ordinary natural-number budget functions. -/
def assembleMemory (V : Verifiers) (q cert : ℕ → ℕ → ℕ) (base : Memory) (w : Word) : Bool :=
  let (i,x) := decode w
  if w = requestAt (q i x.length) i x then
    (witnesses (cert i x.length)).any (fun z => (V i x z).run (fun t =>
      if _h : t.length < w.length ∧ t.length ≤ q i x.length then assembleMemory V q cert base t else false))
  else base w
termination_by w.length

def withBackground (V : Verifiers) (q cert : Budgets) (base : Memory) : Memory :=
  assembleMemory V (fun i n => (q i).eval n) (fun i n => (cert i).eval n) base

def oracle (V : Verifiers) (q cert : Budgets) := withBackground V q cert (fun _ => false)

theorem background_answers (V : Verifiers) (q cert : Budgets) (base : Memory) (i : ℕ) (x : Word) :
    withBackground V q cert base (address q i x) =
      accept V cert i x (cut ((q i).eval x.length) (withBackground V q cert base)) := by
  rw [withBackground, assembleMemory.eq_1, decode_address]
  simp only [requestAt_eq, if_true]
  change accept V cert i x _ = accept V cert i x _
  congr 1
  funext t
  by_cases allowed : t.length ≤ (q i).eval x.length
  · simp [cut, allowed, shorter q i x t allowed]
  · simp [cut, allowed]

theorem answers (V : Verifiers) (q cert : Budgets) (i : ℕ) (x : Word) :
    oracle V q cert (address q i x) =
      accept V cert i x (cut ((q i).eval x.length) (oracle V q cert)) :=
  background_answers V q cert _ i x

def Within (tree : Tree Word Bool) (cap : ℕ) : Prop :=
  ∀ (O : Memory) (w : Word) (r : Bool), (w,r) ∈ tree.trace O → w.length ≤ cap

theorem cut_transparent (tree : Tree Word Bool) (cap : ℕ) (O : Memory) (within : Within tree cap) :
    tree.run (cut cap O) = tree.run O := by
  exact (tree.replay O (cut cap O) (fun w r mem => if_pos (within O w r mem))).2

def fetch (q : Budgets) (i : ℕ) (x : Word) : Tree Word Bool := .ask (address q i x) (fun r => .leaf r)

theorem with_background_read (V : Verifiers) (q s : Budgets) (base : Memory) (i : ℕ) (x : Word)
    (bounded : ∀ w, w.length ≤ (s i).eval x.length → Within (V i x w) ((q i).eval x.length)) :
    let O := withBackground V q s base
    (fetch q i x).cost O = 1 ∧ ((fetch q i x).run O = true ↔
      ∃ w : Word, w.length ≤ (s i).eval x.length ∧ (V i x w).run O = true) := by
  refine ⟨rfl, ?_⟩
  change withBackground V q s base (address q i x) = true ↔ _
  rw [background_answers, accept_iff]
  exact exists_congr (fun w => and_congr_right (fun hw => by rw [cut_transparent _ _ _ (bounded w hw)]))

theorem one_read (V : Verifiers) (q s : Budgets) (i : ℕ) (x : Word)
    (bounded : ∀ w, w.length ≤ (s i).eval x.length → Within (V i x w) ((q i).eval x.length)) :
    let O := oracle V q s
    (fetch q i x).cost O = 1 ∧ ((fetch q i x).run O = true ↔
      ∃ w : Word, w.length ≤ (s i).eval x.length ∧ (V i x w).run O = true) :=
  with_background_read V q s (fun _ => false) i x bounded

/-- Quantifier order fixes one memory before choosing a verifier, input,
certificate, or adaptive verifier transcript. All request writers are native. -/
theorem common_memory (V : Verifiers) (q s : Budgets) : ∃ O : Memory, ∀ i,
    MachineReduction.Writes (address q i) ∧ ∀ x,
    (∀ w, w.length ≤ (s i).eval x.length → Within (V i x w) ((q i).eval x.length)) →
    (fetch q i x).cost O = 1 ∧ ((fetch q i x).run O = true ↔
      ∃ w : Word, w.length ≤ (s i).eval x.length ∧ (V i x w).run O = true) :=
  ⟨oracle V q s, fun i => ⟨native_address q i, one_read V q s i⟩⟩

end PhysicalPnp.PaddedOracle
