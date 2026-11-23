import PhysicalPnp.Machine
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Countable.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite observations of an asymptotic language

A binary finite-state scan compiles to the project's tape machine. Storing a
bounded prefix in finite control gives a single linear-time decider matching
arbitrary observations through a fixed input length.
-/

namespace PhysicalPnp.FiniteObservation

private def scanMachine {q : ℕ} (next : Fin (q+1) → Bool → Fin (q+1))
    (answer : Fin (q+1) → Bool) : Machine where
  extraStates := q
  workSymbols := 0
  transition s symbol := match symbol with
    | .inl (.bit b) => ⟨.right, .live (next s b), symbol⟩
    | _ => ⟨.stay, .halt (answer s), symbol⟩

private theorem input_bit (x : Word) (i : ℕ) (h : i < x.length) :
    layout x [] (i : ℤ) = .bit x[i] := by
  simp [layout, List.getElem?_append_left (show i < (x.map Mark.bit).length by simpa using h),
    List.getElem?_eq_getElem h]

private theorem input_end (x : Word) : layout x [] (x.length : ℤ) = .delimiter := by
  simp [layout, List.getElem?_append_right (show (x.map Mark.bit).length ≤ x.length by simp)]

private theorem scan_prefix {q : ℕ} (next : Fin (q+1) → Bool → Fin (q+1))
    (answer : Fin (q+1) → Bool) (x : Word) (t : ℕ) (ht : t ≤ x.length) :
    let M := scanMachine next answer
    M.run (M.initial x []) t =
      ⟨(t : ℤ), .live ((x.take t).foldl next 0), (M.initial x []).tape⟩ := by
  dsimp only
  induction t with
  | zero => rfl
  | succ t ih =>
    have hbit := input_bit x t (by omega)
    rw [Machine.run, ih (by omega)]
    simp [Machine.step, Machine.action, scanMachine, Machine.initial, hbit, Direction.offset,
      List.foldl_append]
    rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append]
    rfl

private theorem scan_result {q : ℕ} (next : Fin (q+1) → Bool → Fin (q+1))
    (answer : Fin (q+1) → Bool) (x : Word) :
    let M := scanMachine next answer
    (M.run (M.initial x []) (x.length + 1)).control = .halt (answer (x.foldl next 0)) := by
  dsimp only
  rw [Machine.run, scan_prefix _ _ _ _ (Nat.le_refl _)]
  simp [Machine.step, Machine.action, scanMachine, Machine.initial, input_end]

/-- A finite scan really runs on the tape in one step per bit and one delimiter step. -/
theorem linear_scanner {S : Type} [Finite S] (start : S) (next : S → Bool → S)
    (answer : S → Bool) :
    ∃ M : Machine, ∀ x : Word, (M.run (M.initial x []) (x.length + 1)).control =
      .halt (answer (x.foldl next start)) := by
  classical
  letI := Fintype.ofFinite S
  let e := Fintype.equivFin S
  let decode : Fin (Fintype.card S + 1) → S := Fin.cases start e.symm
  let advance (i : Fin (Fintype.card S + 1)) (b : Bool) := (e (next (decode i) b)).succ
  have sim (x : Word) (i : Fin (Fintype.card S + 1)) :
      decode (x.foldl advance i) = x.foldl next (decode i) := by
    induction x generalizing i with
    | nil => rfl
    | cons b xs ih => simp [List.foldl, ih, advance, decode]
  refine ⟨scanMachine advance (answer ∘ decode), fun x => ?_⟩
  simpa [Function.comp, sim, decode] using scan_result advance (answer ∘ decode) x

theorem scanner_inP {S : Type} [Finite S] (start : S) (next : S → Bool → S)
    (answer : S → Bool) : InP (fun x => answer (x.foldl next start)) := by
  obtain ⟨M, h⟩ := linear_scanner start next answer
  exact ⟨M, Polynomial.X + 1, fun x => by simpa using h x⟩

private abbrev Prefix (N : ℕ) := {x : Word // x.length ≤ N}

/-- The trie allocates a separate prefix state to every full-length assignment. -/
theorem prefix_state_count (N : ℕ) : 2 ^ N ≤ Nat.card {x : Word // x.length ≤ N} := by
  letI : Fintype (Prefix N) := (List.finite_length_le Bool N).fintype
  let pack : (Fin N → Bool) → Prefix N := fun v => ⟨List.ofFn v, by simp⟩
  have inj : Function.Injective pack := fun _ _ h => List.ofFn_injective (congrArg Subtype.val h)
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Nat.card_le_card_of_injective pack inj

private def store (N : ℕ) (x : Word) : Option (Prefix N) :=
  if h : x.length ≤ N then some ⟨x, h⟩ else none

private def extend (N : ℕ) : Option (Prefix N) → Bool → Option (Prefix N)
  | none, _ => none
  | some x, b => store N (x.val ++ [b])

private theorem store_append (N : ℕ) (x : Word) (b : Bool) :
    extend N (store N x) b = store N (x ++ [b]) := by
  by_cases h : x.length ≤ N
  · simp [extend, store, h]
  · have long : ¬ x.length + 1 ≤ N := by omega
    simp [extend, store, h, long]

private theorem fold_stores_prefix (N : ℕ) (x : Word) :
    x.foldl (extend N) (store N []) = store N x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih => simp [List.foldl_append, ih, store_append]

/-- A language that rejects all words beyond the cutoff. -/
def truncated (L : Language) (N : ℕ) : Language :=
  fun x => if x.length ≤ N then L x else false

theorem finite_observation_linear (L : Language) (N : ℕ) :
    ∃ M : Machine, ∀ x : Word, (M.run (M.initial x []) (x.length + 1)).control =
      .halt (truncated L N x) := by
  letI : Fintype (Prefix N) := (List.finite_length_le Bool N).fintype
  let label (s : Option (Prefix N)) := s.elim false (fun p => L p.val)
  obtain ⟨M, h⟩ := linear_scanner (store N []) (extend N) label
  refine ⟨M, fun x => ?_⟩
  rw [h, fold_stores_prefix]
  by_cases hx : x.length ≤ N <;> simp [truncated, label, store, hx]

theorem truncated_inP (L : Language) (N : ℕ) : InP (truncated L N) := by
  obtain ⟨M, h⟩ := finite_observation_linear L N
  exact ⟨M, Polynomial.X + 1, fun x => by simpa using h x⟩

/-- State and alphabet sizes and a transition table on a finite domain describe each machine. -/
private theorem countable_machines : Countable Machine := by
  let number : Direction → ℕ
    | .left => 0
    | .stay => 1
    | .right => 2
  have hn : Function.Injective number := by
    intro a b h
    cases a <;> cases b <;> simp_all [number]
  letI : Countable Direction := hn.countable
  letI (q a : ℕ) : Countable (Action q a) := by
    apply Function.Injective.countable (f := fun v : Action q a => (v.move, v.control, v.write))
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    simpa using h
  let unpack : (Σ q : ℕ, Σ a : ℕ, Fin (q+1) → Symbol a → Action q a) → Machine :=
    fun ⟨q, a, table⟩ => ⟨q, a, table⟩
  apply Function.Surjective.countable (f := unpack)
  rintro ⟨q, a, table⟩
  exact ⟨⟨q, a, table⟩, rfl⟩

private abbrev Candidate := Machine × Polynomial ℕ × Polynomial ℕ

private noncomputable def candidateLanguage (c : Candidate) : Language := by
  classical
  exact fun x => decide (∃ w : Word, w.length ≤ c.2.1.eval x.length ∧
    (c.1.run (c.1.initial x w) (c.2.2.eval x.length)).control = .halt true)

/-- Beyond the cutoff, use the length to select a verifier and disagree with its answer. -/
theorem outside_np_completion (L : Language) (N : ℕ) :
    ∃ H : Language, (∀ x : Word, x.length ≤ N → H x = L x) ∧ ¬ InNP H := by
  classical
  letI := countable_machines
  letI : Countable (Polynomial ℕ) := by
    letI : Countable (AddMonoidAlgebra ℕ ℕ) := (inferInstance : Countable (ℕ →₀ ℕ))
    exact (Polynomial.toFinsupp_injective (R := ℕ)).countable
  letI : Nonempty Machine := ⟨scanMachine (q := 0) (fun s _ => s) (fun _ => false)⟩
  obtain ⟨number, onto⟩ := exists_surjective_nat Candidate
  let H : Language := fun x => if x.length ≤ N then L x else
    !(candidateLanguage (number (x.length - (N+1))) x)
  refine ⟨H, fun x hx => by simp [H, hx], ?_⟩
  rintro ⟨V, s, p, _, spec⟩
  obtain ⟨i, hi⟩ := onto (V, s, p)
  let x := List.replicate (N + 1 + i) false
  have len : x.length = N + 1 + i := by simp [x]
  have beyond : ¬ x.length ≤ N := by omega
  have code : x.length - (N+1) = i := by omega
  have same : H x = candidateLanguage (V, s, p) x := by
    apply Bool.eq_iff_iff.mpr
    simpa [candidateLanguage] using spec x
  have opposite : H x = !(candidateLanguage (V, s, p) x) := by simp [H, beyond, code, hi]
  rw [same] at opposite
  exact (Bool.eq_not_self _).mp opposite

/-- Even a complete truth table through a finite length is compatible with both outcomes. -/
theorem opposite_completions (L : Language) (N : ℕ) :
    ∃ easy hard : Language, InP easy ∧ ¬ InNP hard ∧
      ∀ x : Word, x.length ≤ N → easy x = L x ∧ hard x = L x := by
  obtain ⟨hard, agrees, outside⟩ := outside_np_completion L N
  exact ⟨truncated L N, hard, truncated_inP L N, outside,
    fun x hx => ⟨by simp [truncated, hx], agrees x hx⟩⟩

theorem finite_samples (L : Language) (sample : Finset Word) :
    ∃ easy hard : Language, InP easy ∧ ¬ InNP hard ∧
      ∀ x ∈ sample, easy x = L x ∧ hard x = L x := by
  obtain ⟨easy, hard, he, hh, agrees⟩ := opposite_completions L (sample.sup List.length)
  exact ⟨easy, hard, he, hh, fun x hx => agrees x (Finset.le_sup hx)⟩

end PhysicalPnp.FiniteObservation
