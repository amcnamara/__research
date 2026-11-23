import PhysicalPnp.ParityComposition
import PhysicalPnp.ConditionalIsolation

/-! Combine a common table of affine tests into a single first-bit readout
for each original binary input. -/

namespace PhysicalPnp.FilterComposition

open ParityComposition WitnessFilters WitnessIsolation Std.Sat

def experiments {n d} (f : CNF (Fin d)) (table : Advice n d) : List Packet :=
  (List.ofFn fun k : Fin (d+3) => List.ofFn fun i : Fin (8*(n+1)) =>
    (⟨d+k.val*(d+1), filteredCNF f (table k i)⟩ : Packet)).flatten

theorem experiments_length {n d} (f : CNF (Fin d)) (table : Advice n d) :
    (experiments f table).length = (d+3)*(8*(n+1)) := by
  simp [experiments, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  ring

theorem any_report {n d} (f : CNF (Fin d)) (table : Advice n d) :
    bit (compose (experiments f table)) = 1 ↔
      ∃ (k : Fin (d+3)) (i : Fin (8*(n+1))), observedBit f (table k i) = 1 := by
  rw [composed_bit]
  constructor
  · rintro ⟨p,mem,one⟩
    obtain ⟨row,hr,hm⟩ := List.mem_flatten.mp mem
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    exact ⟨k,i,one⟩
  · rintro ⟨k,i,one⟩
    exact ⟨_,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨k,rfl⟩,List.mem_ofFn.mpr ⟨i,rfl⟩⟩,one⟩

/-- A single table depends on the verifier and public length. With this advice,
one exact first residue bit of the composed CNF recognizes all inputs at that length. -/
theorem single_readout (V : Machine) (n w t : ℕ)
    (total : ∀ x : Fin n → Bool, Thermal.TotalAt V (List.ofFn x) w t) :
    let d := HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1)
    ∃ table : Advice n d, ∀ x : Fin n → Bool,
      Thermal.Accepts V (List.ofFn x) w t ↔
        bit (compose (experiments (ParsimoniousCNF.verifierCNF V (List.ofFn x) w t) table)) = 1 := by
  obtain ⟨table,works⟩ := compiled_advice V n w t total
  exact ⟨table,fun x => (works x).trans (any_report _ table).symm⟩

/-- A uniform, executable choice of the table on ordinary input. Its setup evaluates
finite counting sums, for which no polynomial running time is assumed. -/
def calibrated (V : Machine) (x : Word) (w t : ℕ) : Packet :=
  compose (experiments (ParsimoniousCNF.verifierCNF V x w t)
    (ConditionalIsolation.compiledTable V x.length w t))

theorem calibrated_decides (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    Thermal.Accepts V x w t ↔ bit (calibrated V x w t) = 1 := by
  have h := ConditionalIsolation.compiledTable_correct V x.length w t x.get
    (by simpa using total)
  simpa only [List.ofFn_get, calibrated] using h.trans (any_report _ _).symm

private theorem sum_bound {α : Type*} (ps : List α) (v : α → ℕ) (b : ℕ)
    (bounded : ∀ p ∈ ps, v p ≤ b) : (ps.map v).sum ≤ ps.length*b := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have tail := ih (fun a ha => bounded a (by simp [ha]))
    have head := bounded p (by simp)
    simp [Nat.succ_mul]
    omega

/-- Number of declared bits and size in clause headers plus literal occurrences. -/
theorem experiment_size {n d} (f : CNF (Fin d)) (table : Advice n d) :
    let trials := (d+3)*(8*(n+1))
    let a := d+(d+2)*(d+1)
    let b := LocalCNF.records f + (d+2)*(4+d*16)
    (compose (experiments f table)).arity ≤ trials*(a+1)+1 ∧
      LocalCNF.records (compose (experiments f table)).formula ≤ trials*(3*b+7*a+3) := by
  dsimp only
  let a := d+(d+2)*(d+1)
  let b := LocalCNF.records f + (d+2)*(4+d*16)
  let ps := experiments f table
  have bounds (p) (mem : p ∈ ps) : p.arity ≤ a ∧ LocalCNF.records p.formula ≤ b := by
    obtain ⟨row,hr,hm⟩ := List.mem_flatten.mp mem
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    have narrow : (k : ℕ) ≤ d+2 := by omega
    exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ narrow) d,
      (filter_records f (table k i)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ narrow) _)⟩
  constructor
  · rw [composed_arity, ← experiments_length f table]
    exact Nat.add_le_add_right (sum_bound ps _ _ (fun p h => Nat.add_le_add_right (bounds p h).1 1)) 1
  · rw [composed_records, ← experiments_length f table]
    apply sum_bound ps
    intro p h
    obtain ⟨arity,rec⟩ := bounds p h
    have clauses := (LocalCNF.counts_le_records p.formula).1
    change _ ≤ 3*b+7*a+3
    omega

/-- One length-dependent table and one bit per original input for every language
recognized by a bounded verifier. The table in this theorem is existential. -/
theorem np_has_single_readout {L : Language} (hL : InNP L) :
    ∃ (V : Machine) (s p : Polynomial ℕ), ∀ n : ℕ,
      let w := s.eval n
      let t := p.eval n
      let d := HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1)
      ∃ table : Advice n d, ∀ x : Fin n → Bool,
        L (List.ofFn x) = true ↔ bit (compose (experiments
          (ParsimoniousCNF.verifierCNF V (List.ofFn x) w t) table)) = 1 := by
  obtain ⟨V,s,p,total,spec⟩ := hL
  refine ⟨V,s,p,fun n => ?_⟩
  have all (x : Fin n → Bool) : Thermal.TotalAt V (List.ofFn x) (s.eval n) (p.eval n) := by
    simpa [Thermal.TotalAt] using total (List.ofFn x)
  obtain ⟨table,works⟩ := single_readout V n (s.eval n) (p.eval n) all
  refine ⟨table,fun x => ?_⟩
  exact (show L (List.ofFn x) = true ↔ Thermal.Accepts V (List.ofFn x) (s.eval n) (p.eval n) by
    simpa [Thermal.Accepts] using spec (List.ofFn x)).trans (works x)

end PhysicalPnp.FilterComposition
