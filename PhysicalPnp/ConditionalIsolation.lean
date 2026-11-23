import PhysicalPnp.ConditionalIsolationSAT
import PhysicalPnp.WitnessFilters

/-! An executable table for a raw bounded verifier, using exact integer counts. -/

namespace PhysicalPnp.ConditionalIsolation

open WitnessIsolation

def fieldBit : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z ≠ 0)
  left_inv := by decide
  right_inv := by decide

/-- Put the affine offset in row zero; all remaining matrix entries follow it. -/
def seedEquiv (d k : ℕ) : Bits ((d+1)*k) ≃ Seed d k where
  toFun z := (fun i j => fieldBit (z (finProdFinEquiv (i.succ, j))),
    fun j => fieldBit (z (finProdFinEquiv (0, j))))
  invFun p := fun a =>
    let ij := finProdFinEquiv.symm a
    fieldBit.symm ((Fin.cons (α := fun _ : Fin (d+1) => Bucket k) p.2 p.1 ij.1) ij.2)
  left_inv := by
    intro z
    funext a
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
    cases i using Fin.cases <;> simp
  right_inv := by
    rintro ⟨matrix,offset⟩
    simp

def levelInputs {n d : ℕ} (family : Bits n → Finset (Input d)) (k : ℕ) : Finset (Bits n) :=
  Finset.univ.filter (fun x => (family x).Nonempty ∧ level (family x).card = k)

/-- The CNF gadget with the tag pinned to zero, encoded as the ordinary finite bit-set family
used to calibrate the full matrix-and-offset distribution. -/
def tagZero {q : ℕ} (f : Std.Sat.CNF (Fin q)) : Finset (Input (q+2)) :=
  let encode : (Bool × Bits q) ↪ Input (q+2) :=
    ⟨fun p => fromBits (Fin.cons false (Fin.cons p.1 p.2)), by
      rintro ⟨m,a⟩ ⟨n,b⟩ same
      have eq := congrArg asBits same
      simp only [asBits_fromBits, Fin.cons_inj, true_and] at eq
      exact Prod.ext eq.1 eq.2⟩
  (Finset.univ.filter (fun p : Bool × Bits q => (SAT.gadget f).eval (SAT.assign false p.1 p.2))).map encode

theorem tagZero_count {q : ℕ} (f : Std.Sat.CNF (Fin q)) : (tagZero f).card = SAT.modelCount f + 1 := by
  simpa only [tagZero, Finset.card_map, SAT.tagCount, Bool.false_eq_true, if_false] using SAT.gadget_counts f false

/-- Deciding membership in the actual level-two calibration pool on an always-positive instance
already decides whether the supplied source CNF is unsatisfiable. -/
theorem level_two_iff_unsat {q : ℕ} (f : Std.Sat.CNF (Fin q)) :
    (fun _ : Fin 0 => false) ∈ levelInputs (fun _ => tagZero f) 2 ↔ ¬ ∃ a, f.eval a = true := by
  rw [← SAT.modelCount_pos]
  simp only [levelInputs, Finset.mem_filter, Finset.mem_univ, true_and, ← Finset.card_pos, tagZero_count, level]
  have all := Nat.log_eq_zero_iff (b := 2) (n := SAT.modelCount f + 1)
  omega

def affineGood {n d : ℕ} (family : Bits n → Finset (Input d)) (k : ℕ) (x : Bits n)
    (z : Bits ((d+1)*k)) : Bool := decide ((survivors (family x) (seedEquiv d k z)).card = 1)

private theorem many_at_level {d : ℕ} (s : Finset (Input d)) (yes : s.Nonempty) :
    Fintype.card (Seed d (level s.card)) ≤ 8 * (WitnessFilters.useful s (level s.card)).card := by
  let k := level s.card
  have rate := (known_level s yes).2
  change (1:ℚ)/8 ≤ (∑ h : Seed d k, if (survivors s h).card = 1 then 1 else 0) /
    (Fintype.card (Seed d k) : ℚ) at rate
  have num : (∑ h : Seed d k, if (survivors s h).card = 1 then (1:ℚ) else 0) =
      (WitnessFilters.useful s k).card := by
    rw [← Finset.sum_filter]
    simp [WitnessFilters.useful]
  rw [num] at rate
  have den : (0:ℚ) < Fintype.card (Seed d k) := by exact_mod_cast Fintype.card_pos
  have ratio := (le_div_iff₀ den).mp rate
  have result : (Fintype.card (Seed d k) : ℚ) ≤ 8 * (WitnessFilters.useful s k).card := by linarith
  exact_mod_cast result

private theorem affine_density {n d k : ℕ} (family : Bits n → Finset (Input d))
    (x : Bits n) (member : x ∈ levelInputs family k) :
    2^((d+1)*k) ≤ 8 * (Finset.univ.filter (fun z => affineGood family k x z = true)).card := by
  obtain ⟨yes,eq⟩ := (Finset.mem_filter.mp member).2
  have count : (Finset.univ.filter (fun z => affineGood family k x z = true)).card =
      (WitnessFilters.useful (family x) k).card := by
    simp only [affineGood, decide_eq_true_eq, WitnessFilters.useful, Finset.card_filter]
    exact (seedEquiv d k).sum_comp (fun s => if (survivors (family x) s).card = 1 then 1 else 0)
  rw [count, ← seed_bits, ← eq]
  exact many_at_level (family x) yes

def levelRows {n d : ℕ} (family : Bits n → Finset (Input d)) (k : ℕ) :=
  rows (affineGood family k) (8*(n+1)) (levelInputs family k)

@[simp] theorem levelRows_length {n d : ℕ} (family : Bits n → Finset (Input d)) (k : ℕ) :
    (levelRows family k).length = 8*(n+1) := rows_length ..

def filterTable {n d : ℕ} (family : Bits n → Finset (Input d)) : WitnessFilters.Advice n d := fun k i =>
  seedEquiv d k ((levelRows family k).get ⟨i, by simp⟩)

theorem filterTable_isolates {n d : ℕ} (family : Bits n → Finset (Input d)) (x : Bits n)
    (yes : (family x).Nonempty) :
    ∃ (k : Fin (d+3)) (i : Fin (8*(n+1))), (survivors (family x) (filterTable family k i)).card = 1 := by
  let k : Fin (d+3) := ⟨level (family x).card, by have := (known_level (family x) yes).1; omega⟩
  have small : (levelInputs family k).card < 2^(n+1) := by
    have bound : (levelInputs family k).card ≤ 2^n := by simpa [Bits] using (levelInputs family k).card_le_univ
    have nz : 0 < 2^n := pow_pos (by decide) _
    rw [pow_succ]
    omega
  obtain ⟨z, hz, good⟩ := rows_cover (affineGood family k) (levelInputs family k)
    (by decide : 0 < 8) (affine_density family) small x (by simp [levelInputs, k, yes])
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (show z ∈ levelRows family k from hz)
  refine ⟨k, ⟨i, by simpa using i.isLt⟩, ?_⟩
  exact of_decide_eq_true good

theorem filterTable_correct {n d : ℕ} (family : Bits n → Finset (Input d)) (x : Bits n) :
    (family x).Nonempty ↔ ∃ (k : Fin (d+3)) (i : Fin (8*(n+1))),
      Odd (survivors (family x) (filterTable family k i)).card := by
  constructor
  · intro yes
    obtain ⟨k,i,single⟩ := filterTable_isolates family x yes
    exact ⟨k,i,single.symm ▸ (by decide : Odd 1)⟩
  · rintro ⟨k,i,odd⟩
    by_contra no
    simp [Finset.not_nonempty_iff_eq_empty.mp no, survivors] at odd

def rawTable (V : Machine) (n w t : ℕ) : WitnessFilters.Advice n (w+1) :=
  filterTable (fun x : Bits n => WitnessFilters.witnesses V (List.ofFn x) w t)

theorem rawTable_correct (V : Machine) (n w t : ℕ) (x : Bits n) :
    Thermal.Accepts V (List.ofFn x) w t ↔
      ∃ (k : Fin ((w+1)+3)) (i : Fin (8*(n+1))),
        Odd (survivors (WitnessFilters.witnesses V (List.ofFn x) w t) (rawTable V n w t k i)).card :=
  (WitnessFilters.witnesses_nonempty V _ w t).symm.trans
    (filterTable_correct (fun y : Bits n => WitnessFilters.witnesses V (List.ofFn y) w t) x)

def compiledTable (V : Machine) (n w t : ℕ) :
    WitnessFilters.Advice n (HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1)) :=
  filterTable (fun x : Bits n => modelSet (ParsimoniousCNF.verifierCNF V (List.ofFn x) w t))

theorem compiledTable_correct (V : Machine) (n w t : ℕ) (x : Bits n)
    (total : Thermal.TotalAt V (List.ofFn x) w t) :
    let d := HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1)
    Thermal.Accepts V (List.ofFn x) w t ↔ ∃ (k : Fin (d+3)) (i : Fin (8*(n+1))),
      observedBit (ParsimoniousCNF.verifierCNF V (List.ofFn x) w t) (compiledTable V n w t k i) = 1 := by
  let family := fun y : Bits n => modelSet (ParsimoniousCNF.verifierCNF V (List.ofFn y) w t)
  have equiv := (modelSet_nonempty (ParsimoniousCNF.verifierCNF V (List.ofFn x) w t)).trans
    (ParsimoniousCNF.verifierCNF_sat_iff V _ _ _ total)
  apply equiv.symm.trans
  simpa only [observedBit_one, Nat.odd_iff, compiledTable, family] using filterTable_correct family x

end PhysicalPnp.ConditionalIsolation
