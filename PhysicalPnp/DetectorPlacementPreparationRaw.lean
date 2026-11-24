import PhysicalPnp.DetectorPlacementPreparation

/-! End-to-end metering for one public detector pulse. Each occupied site is emitted
once as a tagged dense word. Formula parsing follows the original binary grammar,
including the clause and file end markers and noncanonical numeric spellings. -/
namespace PhysicalPnp.DetectorPlacement.Preparation

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)

/-- Compute the number of address bits by repeated halving of the record count.
Each round charges for its decreasing binary counter, bounded here by its value. -/
private def width (m : ℕ) : Meter ℕ :=
  if h : 2≤m then
    let r := width (m/2)
    ⟨r.value+1,r.work+m+6⟩
  else ⟨1,3⟩
termination_by m
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem width_value (m : ℕ) : (width m).value=m.log2+1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [width,Nat.log2]
    by_cases h : 2≤m
    · simp only [dif_pos h,if_pos h]
      rw [ih _ (Nat.div_lt_self (by omega) (by decide))]
    · simp [h]

private theorem width_work (m : ℕ) : (width m).work≤4*(m+1)^2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [width]
    split
    next h =>
      have lt : m/2<m := Nat.div_lt_self (by omega) (by decide)
      have up : (width (m/2)).work≤4*m^2 := (ih _ lt).trans (by gcongr; omega)
      change (width (m/2)).work+m+6 ≤ _
      nlinarith only [up,h,Nat.zero_le m]
    next h =>
      change 3≤4*(m+1)^2
      nlinarith only [Nat.zero_le m,Nat.zero_le (m^2)]

/-- Compute the ticket width directly from the dense arity and formula spine,
read the bounded address, and emit just the selected distinct site records. -/
def prepare (F : CNF (Fin n)) (bits : Word) : Meter (Option (List (Site n))) :=
  let m := 1+n+F.length
  let wd := width m
  let a := readAddress wd.value bits
  let setup := wd.work+a.work+4*m+8
  match a.value with
  | none => ⟨none,setup+1⟩
  | some j =>
    let r := selected F j
    ⟨some r.value,setup+r.work+2⟩

private theorem prepared_width (F : CNF (Fin n)) :
    (width (1+n+F.length)).value=seedBits F := by rw [width_value,seedBits,pattern_count]

theorem prepare_good (F : CNF (Fin n)) (seed : Fin (seedBits F)→Bool) :
    (prepare F (List.ofFn seed)).value=some (selected F (slot F seed).val).value := by
  simp only [prepare,prepared_width,readAddress_ofFn]
  rfl

theorem prepare_bad (F : CNF (Fin n)) (bits : Word) (h : bits.length≠seedBits F) :
    (prepare F bits).value=none := by simp only [prepare,prepared_width,readAddress_bad _ _ h]

theorem prepare_work (F : CNF (Fin n)) (bits : Word) :
    (prepare F bits).work ≤
      8*(1+n+F.length+2)^2+4*(1+n+F.length)+5*(LocalCNF.records F+1)^2+30 := by
  let m := 1+n+F.length
  have b : (width m).value≤m+1 := by rw [width_value]; exact Nat.add_le_add_right (Nat.log2_le_self _) 1
  have aw : (readAddress (width m).value bits).work ≤ 4*(m+2)^2+2 :=
    (address_work _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left (Nat.add_le_add_right b 1) 2)) 2)
  have ww : (width m).work ≤ 4*(m+2)^2 := (width_work _).trans (by gcongr; omega)
  dsimp only [m] at aw ww
  cases h : (readAddress (width (1+n+F.length)).value bits).value with
  | none => simp only [prepare,h]; omega
  | some j =>
    have sw := selected_work F j
    simp only [prepare,h]
    omega

/-- The tag carries the number of dense variables, so the emitted coordinates are
ordinary finite labels independent of the spelling or magnitude of original names. -/
structure Pulse where
  arity : ℕ
  sites : List (Site arity)
  deriving Repr

/-- Parse and pack the public file once. Malformed files return immediately. On a
valid file only the required number of fair symbols plus one end probe are read. -/
def raw (w bits : Word) : Meter (Option Pulse) :=
  let f := ClauseLocalBlocks.parsePacked w
  match f.value with
  | none => ⟨none,f.work+2⟩
  | some p =>
    let r := prepare p.formula bits
    ⟨r.value.map (fun xs=>⟨p.names.length,xs⟩),f.work+r.work+p.names.length+4⟩

theorem raw_malformed (w bits : Word) (bad : SpectralRawFormula.parse w=none) :
    (raw w bits).value=none ∧ (raw w bits).work≤35*(w.length+1)^3+2 := by
  simp only [raw,ClauseLocalBlocks.parsePacked_value,bad,true_and]
  exact Nat.add_le_add_right (ClauseLocalBlocks.parsePacked_work _) 2

theorem raw_badAddress (w bits : Word) (p : SpectralRawFormula.Packed)
    (parsed : SpectralRawFormula.parse w=some p) (bad : bits.length≠seedBits p.formula) :
    (raw w bits).value=none := by
  simp [raw,ClauseLocalBlocks.parsePacked_value,parsed,prepare_bad _ _ bad]

/-- Exact pattern and exact address multiplicities are preserved, even for a clause
with no literals or repeated literals, an empty file formula, or a padding slot. -/
theorem raw_emit (w : Word) (p : SpectralRawFormula.Packed)
    (parsed : SpectralRawFormula.parse w=some p) (seed : Fin (seedBits p.formula)→Bool) :
    ∃ xs : List (Site p.names.length),
      (raw w (List.ofFn seed)).value=some ⟨p.names.length,xs⟩ ∧
      xs.Nodup ∧ xs.toFinset=emit p.formula seed := by
  let i := slot p.formula seed
  refine ⟨(selected p.formula i.val).value,?_,selected_nodup ..,?_⟩
  · simp only [raw,ClauseLocalBlocks.parsePacked_value,parsed,prepare_good,Option.map_some]
    rfl
  · rw [selected_set,List.getElem?_eq_getElem i.isLt]
    rfl

/-- Any event on the prepared sites has one fair address per matching padded slot,
including separate slots whose emitted site lists represent the same pattern. -/
def eventEquiv (F : CNF (Fin n)) (event : Pattern n→Prop) :
    {s : Fin (seedBits F)→Bool //
      ∃ xs : List (Site n), (prepare F (List.ofFn s)).value=some xs ∧ event xs.toFinset} ≃
      {i : Fin (padded F).length // event ((padded F).get i)} :=
  (slotEquiv F).subtypeEquiv fun s => by
    rw [prepare_good]
    simp only [Option.some.injEq,exists_eq_left']
    rw [selected_set,List.getElem?_eq_getElem (slot F s).isLt]
    rfl

/-- The random input uses logarithmically many bits in the raw file length. The
additional probe checks the end marker and consumes no random bit. -/
theorem raw_fair_bits (w : Word) (p : SpectralRawFormula.Packed)
    (parsed : SpectralRawFormula.parse w=some p) (s : Fin (seedBits p.formula)→Bool) :
    (readAddress (seedBits p.formula) (List.ofFn s)).probes=seedBits p.formula+1 ∧
    seedBits p.formula≤(2*w.length+1).log2+1 := by
  refine ⟨by simp only [address_probes,List.length_ofFn,min_self],?_⟩
  apply Nat.add_le_add_right
  apply (Nat.le_log2 (by omega)).2
  have pos : (patterns p.formula).length≠0 := by rw [pattern_count]; omega
  exact (Nat.log2_self_le pos).trans (raw_size w p parsed).1

/-- An unconditional raw bound in indexed list/word operations. The packed parser,
width computation, fair-symbol probes, counter arithmetic, selected-clause scan,
deduplication, and construction of the output site list are included. -/
theorem raw_work (w bits : Word) : (raw w bits).work≤180*(w.length+1)^3 := by
  cases h : SpectralRawFormula.parse w with
  | none =>
    have up := (raw_malformed w bits h).2
    nlinarith only [up,Nat.zero_le w.length,Nat.zero_le (w.length^2),Nat.zero_le (w.length^3)]
  | some p =>
    obtain ⟨hn,hf,hr⟩ := SpectralRawFormula.parameter_bounds w p h
    have b : (prepare p.formula bits).work≤
        8*(2*w.length+3)^2+4*(2*w.length+1)+5*(w.length+1)^2+30 := by
      apply (prepare_work _ _).trans
      have hm : 1+p.names.length+p.formula.length≤2*w.length+1 := by omega
      have hm' : 1+p.names.length+p.formula.length+2≤2*w.length+3 := by omega
      have sq := Nat.pow_le_pow_left hm' 2
      have records := Nat.pow_le_pow_left (Nat.add_le_add_right hr 1) 2
      omega
    have parse := ClauseLocalBlocks.parsePacked_work w
    simp only [raw,ClauseLocalBlocks.parsePacked_value,h]
    nlinarith only [b,parse,hn,Nat.zero_le w.length,Nat.zero_le (w.length^2),Nat.zero_le (w.length^3)]

end PhysicalPnp.DetectorPlacement.Preparation
