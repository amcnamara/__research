import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# How many bits must cross a cut to decide pinned SAT?

One party holds a CNF. The other party pins every variable with a unit clause
and must learn whether the conjunction is satisfiable. Protocols use
deterministic, fixed-length classical messages. Local computation is free in
the communication bound. The separate evaluator counts clause and literal visits.
-/

namespace PhysicalPnp.Transmission

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Literal (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := List (Literal n)
abbrev CNF (n : ℕ) := List (Clause n)

def Holds (z : Word n) (c : Clause n) : Prop :=
  ∃ l ∈ c, z l.1 = l.2

def Models (z : Word n) (f : CNF n) : Prop :=
  ∀ c ∈ f, Holds z c

def Satisfiable (f : CNF n) : Prop := ∃ z, Models z f

/-- A unit clause fixes each coordinate of the right party's assignment. -/
def pins (q : Word n) : CNF n :=
  (List.finRange n).map fun i => [(i, q i)]

theorem models_pins_iff {z q : Word n} : Models z (pins q) ↔ z = q := by
  constructor
  · intro h
    funext i
    have hc := h [(i, q i)] (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    simpa [Holds] using hc
  · rintro rfl c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    simp [Holds]

theorem pinned_sat_iff (f : CNF n) (q : Word n) :
    Satisfiable (f ++ pins q) ↔ Models q f := by
  constructor
  · rintro ⟨z, hz⟩
    have he : z = q := models_pins_iff.mp fun c hc => hz c (List.mem_append_right _ hc)
    subst z
    exact fun c hc => hz c (List.mem_append_left _ hc)
  · intro h
    refine ⟨q, fun c hc => ?_⟩
    exact (List.mem_append.mp hc).elim (h c) (models_pins_iff.mpr rfl c)

/-- This clause excludes exactly the assignment `q`. -/
def block (q : Word n) : Clause n :=
  (List.finRange n).map fun i => (i, !(q i))

theorem holds_block_iff {z q : Word n} : Holds z (block q) ↔ z ≠ q := by
  constructor
  · rintro ⟨l, hl, hv⟩ rfl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact (Bool.eq_not_self _).mp hv
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨(i, !(q i)), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
      Bool.eq_not_of_ne hi⟩

/-- Public, explicit binary indexing for truth tables and messages. -/
def wordIndex (n : ℕ) : Word n ≃ Fin (2 ^ n) :=
  ((Equiv.refl (Fin n)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

def assignments (n : ℕ) : List (Word n) :=
  (List.finRange (2 ^ n)).map (wordIndex n).symm

theorem mem_assignments (q : Word n) : q ∈ assignments n := by
  exact List.mem_map.mpr ⟨wordIndex n q, List.mem_finRange _, (wordIndex n).symm_apply_apply q⟩

theorem length_assignments (n : ℕ) : (assignments n).length = 2 ^ n := by
  simp [assignments]

/-- The CNF lists one blocking clause for each rejected assignment. -/
def tableCNF (t : Word n → Bool) : CNF n :=
  ((assignments n).filter fun q => !(t q)).map block

theorem models_table_iff (t : Word n → Bool) (q : Word n) :
    Models q (tableCNF t) ↔ t q = true := by
  constructor
  · intro h
    cases verdict : t q with
    | false =>
      have present : block q ∈ tableCNF t := List.mem_map.mpr
        ⟨q, List.mem_filter.mpr ⟨mem_assignments q, by simp [verdict]⟩, rfl⟩
      exact False.elim ((holds_block_iff.mp (h _ present)) rfl)
    | true => rfl
  · intro h c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    apply holds_block_iff.mpr
    rintro rfl
    simpa [h] using (List.mem_filter.mp hv).2

theorem false_table_clause_count (n : ℕ) :
    (tableCNF (fun _ : Word n => false)).length = 2 ^ n := by
  simp [tableCNF, length_assignments]

/-- A decoder able to recover every queried bit distinguishes every truth table. -/
private theorem table_injective {M : Type*} (encode : (Word n → Bool) → M)
    (readout : M → Word n → Prop)
    (correct : ∀ t q, readout (encode t) q ↔ t q = true) : Function.Injective encode := by
  intro a b h
  funext q
  apply Bool.eq_iff_iff.mpr
  have left := correct a q
  rw [h] at left
  exact left.symm.trans (correct b q)

/-- The receiver starts with `cached` bits about the formula, sends `back` bits
depending on that cache and its query, and receives `forth` bits in reply. -/
theorem preload_feedback_bound {n cached back forth : ℕ} (preload : CNF n → Word cached)
    (ask : Word cached → Word n → Word back) (reply : CNF n → Word back → Word forth)
    (readout : Word cached → Word forth → Word n → Prop)
    (correct : ∀ f q, readout (preload f) (reply f (ask (preload f) q)) q ↔
      Satisfiable (f ++ pins q)) : 2 ^ n ≤ cached + forth * 2 ^ back := by
  classical
  -- Store the cache together with a reply for each possible first message.
  have inj := table_injective (fun t => (preload (tableCNF t), reply (tableCNF t)))
    (fun info q => readout info.1 (info.2 (ask info.1 q)) q)
    (fun t q => (correct _ q).trans ((pinned_sat_iff _ q).trans (models_table_iff t q)))
  have count := Fintype.card_le_of_injective _ inj
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa only [Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.pow_add, Nat.pow_mul] using count

theorem feedback_bound {n back forth : ℕ}
    (ask : Word n → Word back) (reply : CNF n → Word back → Word forth)
    (readout : Word forth → Word n → Prop)
    (correct : ∀ f q, readout (reply f (ask q)) q ↔ Satisfiable (f ++ pins q)) :
    2 ^ n ≤ forth * 2 ^ back := by
  simpa using preload_feedback_bound (cached := 0) (fun _ => Fin.elim0) (fun _ => ask)
    reply (fun _ => readout) correct

/-- With no feedback, `lanes` bits per tick for `ticks` ticks must suffice to
distinguish all left truth tables through the fixed-length forward transcript. -/
theorem one_way_cut_bound {n lanes ticks : ℕ} (send : CNF n → Word (lanes * ticks))
    (readout : Word (lanes * ticks) → Word n → Prop)
    (correct : ∀ f q, readout (send f) q ↔ Satisfiable (f ++ pins q)) :
    2 ^ n ≤ lanes * ticks := by
  simpa using feedback_bound (back := 0) (fun _ => Fin.elim0) (fun f _ => send f) readout correct

/-- Unrestricted local computation gives every split decision problem a one-way
protocol using the length of the left input. -/
theorem send_input {Y : Type*} (answer : Word m → Y → Prop) :
    ∃ (send : Word m → Word m) (readout : Word m → Y → Prop),
      ∀ x y, readout (send x) y ↔ answer x y :=
  ⟨id, answer, fun _ _ => Iff.rfl⟩

/-- Any fixed-length encoding that represents all these SAT residuals already
requires this many input bits, even when only queried membership must survive. -/
theorem description_bound {n bits : ℕ} (encode : (Word n → Bool) → Word bits)
    (parse : Word bits → CNF n)
    (faithful : ∀ t q, Satisfiable (parse (encode t) ++ pins q) ↔ t q = true) :
    2 ^ n ≤ bits := by
  classical
  have inj := table_injective encode (fun message q => Satisfiable (parse message ++ pins q)) faithful
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa only [Word, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
    Fintype.card_le_of_injective _ inj

/-- Evaluate one clause and count literal reads. Every literal is inspected. -/
def inspectClause (q : Word n) : Clause n → Bool × ℕ
  | [] => (false, 0)
  | l :: ls =>
    let tail := inspectClause q ls
    (decide (q l.1 = l.2) || tail.1, tail.2 + 1)

theorem inspectClause_spec (q : Word n) (c : Clause n) :
    ((inspectClause q c).1 = true ↔ Holds q c) ∧ (inspectClause q c).2 = c.length := by
  induction c with
  | nil => simp [inspectClause, Holds]
  | cons l ls ih => simp [inspectClause, Holds, ih.1, ih.2, exists_or, or_and_right]

/-- Evaluate a CNF and count clause headers and literal reads. -/
def inspect (q : Word n) : CNF n → Bool × ℕ
  | [] => (true, 0)
  | c :: cs =>
    let clause := inspectClause q c
    let tail := inspect q cs
    (clause.1 && tail.1, 1 + clause.2 + tail.2)

def records : CNF n → ℕ
  | [] => 0
  | c :: cs => 1 + c.length + records cs

theorem inspect_pinned (q : Word n) (f : CNF n) :
    ((inspect q f).1 = true ↔ Satisfiable (f ++ pins q)) ∧ (inspect q f).2 = records f := by
  rw [pinned_sat_iff]
  induction f with
  | nil => simp [inspect, Models, records]
  | cons c cs ih =>
    have hc := inspectClause_spec q c
    simp [inspect, Models, records, hc.1, hc.2, ih.1, ih.2]

/-- A truth-table bit can live in the cache or at a position in one possible reply. -/
private def slotIndex (cached back forth : ℕ) :
    (Fin cached ⊕ (Fin forth × Word back)) ≃ Fin (cached + forth * 2 ^ back) :=
  let replies := ((Equiv.refl (Fin forth)).prodCongr (wordIndex back)).trans finProdFinEquiv
  ((Equiv.refl (Fin cached)).sumCongr replies).trans finSumFinEquiv

/-- A complete characterization when the two local computations and preload
construction have unbounded time. All possible cache, question and reply lengths
are covered, including zero. -/
theorem protocol_exists_iff (n cached back forth : ℕ) :
    (∃ (preload : CNF n → Word cached) (ask : Word cached → Word n → Word back)
       (reply : CNF n → Word back → Word forth) (readout : Word cached → Word forth → Word n → Prop),
       ∀ f q, readout (preload f) (reply f (ask (preload f) q)) q ↔ Satisfiable (f ++ pins q)) ↔
    2 ^ n ≤ cached + forth * 2 ^ back := by
  constructor
  · rintro ⟨preload, ask, reply, readout, correct⟩
    exact preload_feedback_bound preload ask reply readout correct
  · intro budget
    let index := slotIndex cached back forth
    let place (q : Word n) := index.symm (Fin.castLE budget (wordIndex n q))
    -- Pad unused positions with false. Occupied positions contain their assignment's answer.
    let bitAt (f : CNF n) (slot) := if h : (index slot).val < 2 ^ n then
      (inspect ((wordIndex n).symm ⟨(index slot).val, h⟩) f).1 else false
    have occupied (f : CNF n) (q : Word n) : bitAt f (place q) = (inspect q f).1 := by
      simp [bitAt, place, (wordIndex n q).isLt]
    let ask (q : Word n) : Word back := match place q with
      | .inl _ => fun _ => false
      | .inr (_, message) => message
    let readout (cache : Word cached) (answer : Word forth) (q : Word n) : Prop :=
      match place q with
      | .inl i => cache i = true
      | .inr (i, _) => answer i = true
    refine ⟨fun f i => bitAt f (.inl i), fun _ => ask,
      fun f message i => bitAt f (.inr (i, message)), readout, ?_⟩
    intro f q
    rw [← (inspect_pinned q f).1, ← occupied f q]
    cases loc : place q with
    | inl i => simp [readout, ask, loc]
    | inr pair =>
      obtain ⟨i, message⟩ := pair
      simp [readout, ask, loc]

/-- Reply to a prefix by sending one evaluated bit for each suffix, in binary order. -/
def prefixReply {back rest : ℕ} (f : CNF (back + rest)) (pre : Word back) :
    Word (2 ^ rest) := fun i => (inspect (Fin.append pre ((wordIndex rest).symm i)) f).1

theorem prefix_protocol_correct {back rest : ℕ} (f : CNF (back + rest))
    (q : Word (back + rest)) :
    prefixReply f (fun i => q (Fin.castAdd rest i))
      (wordIndex rest (fun j => q (Fin.natAdd back j))) = true ↔
      Satisfiable (f ++ pins q) := by
  rw [prefixReply, Equiv.symm_apply_apply, Fin.append_castAdd_natAdd]
  exact (inspect_pinned q f).1

theorem prefix_matches_bound (back rest : ℕ) :
    2 ^ (back + rest) = 2 ^ rest * 2 ^ back := by rw [pow_add, Nat.mul_comm]

end PhysicalPnp.Transmission
