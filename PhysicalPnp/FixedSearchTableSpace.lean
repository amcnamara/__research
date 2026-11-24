import PhysicalPnp.FixedSearchNativeLookup
import PhysicalPnp.FixedSearchWork

/-! Unary addresses in the native lookup are polynomial in a guest's
catalog number. This includes malformed codes, sparse unbounded fields,
and every visited state on an arbitrary raw lookup input. -/
namespace PhysicalPnp.FixedSearchNativeLookup

open FixedSearch Program

def Bounded (h : ℕ) (tab : Table) : Prop :=
  ∀ r∈tab, ∀ op∈r, op.next ≤ h ∧ op.write ≤ h

private theorem decode_fields (w : Word) : Bounded (2^w.length) (decode w) := by
  intro r hr op hop
  cases parsed : HistoryCNF.parse w with
  | none => simp [decode,parsed] at hr
  | some f =>
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (by simpa only [decode,parsed,Option.getD_some] using hr)
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hop
    have p : SpectralRawFormula.parse w = some (SpectralRawFormula.pack f) := by simp [SpectralRawFormula.parse,parsed]
    have small := (SpectralRawFormula.name_bound w _ p l.1 (SpectralRawFormula.member f c l hc hl)).le
    exact ⟨(Nat.unpair_left_le _).trans small,
      (Nat.unpair_left_le _).trans ((Nat.unpair_right_le _).trans small)⟩

private theorem constant_fields (b : Bool) {h : ℕ} (room : 4 ≤ h) : Bounded h (source (constant b)) := by
  intro r hr v hv
  obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hv
  change label (.halt b : Control 0) ≤ h ∧ symbol ((ConeLoader.symbolIndex 0).symm c) ≤ h
  simp only [symbol,Equiv.apply_symm_apply]
  cases b
  · exact ⟨Nat.zero_le _,c.isLt.le.trans room⟩
  · exact ⟨(by omega : 1 ≤ h),c.isLt.le.trans room⟩

theorem catalog_fields (i : ℕ) : Bounded (i+4) (catalog i) := by
  rcases i with _|_|j
  · exact constant_fields false (by decide)
  · exact constant_fields true (by decide)
  · intro r hr v hv
    have h := decode_fields (OracleCantorCode.unrank j) r hr v hv
    have bits := OracleCantorCode.first_at_length (OracleCantorCode.unrank j)
    rw [OracleCantorCode.rank_unrank] at bits
    omega

theorem bounded_lookup {h : ℕ} {tab : Table} (bounded : Bounded h tab) (r c : ℕ) :
    (lookup tab r c).next ≤ h ∧ (lookup tab r c).write ≤ h := by
  cases row : tab[r]? with
  | none => simp [lookup,row,fallback]
  | some s =>
    cases entry : s[c]? with
    | none => simp [lookup,row,entry,fallback]
    | some op => simpa [lookup,row,entry] using bounded s (List.mem_of_getElem? row) op (List.mem_of_getElem? entry)

private theorem matrix_bound {h : ℕ} {tab : Table} (bounded : Bounded h tab) :
    matrixSize (image tab) ≤ 1+volume tab*(4*h+10) := by
  have row (r : List Instruction) (hr : ∀ op ∈ r, op.next ≤ h ∧ op.write ≤ h) :
      rowSize (r.map instruction) ≤ 1+r.length*(4*h+10) := by
    induction r with
    | nil => simp [rowSize]
    | cons a as ih =>
      have ⟨q,w⟩ := hr a (by simp)
      have rest := ih (fun v hv=>hr v (by simp [hv]))
      simp only [rowSize,List.map_cons,List.sum_cons,instruction_length,List.length_cons,Nat.succ_mul] at *
      omega
  induction tab with
  | nil => simp [matrixSize,image,volume]
  | cons r rs ih =>
    have tail := ih (fun s hs=>bounded s (by simp [hs]))
    have head := row r (bounded _ (by simp))
    simp only [matrixSize,image,volume,List.map_cons,List.length_cons,List.sum_cons] at *
    rw [show rs.length+1+(r.length+(rs.map List.length).sum)=
      rs.length+(rs.map List.length).sum+r.length+1 by omega,Nat.succ_mul,Nat.add_mul]
    omega

theorem table_bits (i : ℕ) : matrixSize (image (catalog i)) ≤ 1+(i+5)*(4*(i+4)+10) :=
  (matrix_bound (catalog_fields i)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (catalog_volume i)) _)

private theorem read_bound {h : ℕ} (marks : 3 ≤ h) (x : Word) (p : ℤ) (log : List (ℤ×ℕ))
    (entries : ∀ v ∈ log,v.2 ≤ h) : readCell x p log ≤ h := by
  induction log with
  | nil => exact (Nat.le_of_lt_succ (ConeLoader.markIndex (layout x [] p)).isLt).trans marks
  | cons entry tail ih =>
    by_cases atHead : p=entry.1
    · simpa [readCell,atHead] using entries entry (by simp)
    · simpa [readCell,atHead] using ih (fun v hv=>entries v (by simp [hv]))

/-- Every live control and every guest-written symbol has a bounded
unary spelling, even when program decoding used arbitrary binary fields. -/
theorem fields_run (i : ℕ) (x : Word) (t : ℕ) :
    (run (catalog i) x t).pc ≤ i+4 ∧ ∀ v ∈ (run (catalog i) x t).writes,v.2 ≤ i+4 := by
  induction t with
  | zero => simp [run,initial]
  | succ t ih =>
    let s := run (catalog i) x t
    change (step (catalog i) x s).pc ≤ i+4 ∧ ∀ v ∈ (step (catalog i) x s).writes, v.2 ≤ i+4
    rcases pc : s.pc with _|_|q
    · simp only [step,pc]; exact ⟨by omega,ih.2⟩
    · simp only [step,pc]; exact ⟨by omega,ih.2⟩
    · let a := lookup (catalog i) q (readCell x s.pos s.writes)
      have ok := bounded_lookup (catalog_fields i) q (readCell x s.pos s.writes)
      change (step (catalog i) x s).pc ≤ i+4 ∧ ∀ v ∈ (step (catalog i) x s).writes,v.2 ≤ i+4
      simp only [step,pc,List.mem_cons]
      exact ⟨ok.1,fun v mem=>mem.elim (fun eq=>eq ▸ ok.2) (ih.2 v)⟩

def requestCeiling (i : ℕ) := 2*(i+4)+3+(i+5)*(4*(i+4)+10)

theorem reachable_request (i : ℕ) (x : Word) (t r : ℕ) (live : (run (catalog i) x t).pc=r+2) :
    let s := run (catalog i) x t
    (request (image (catalog i)) r (readCell x s.pos s.writes)).length ≤ requestCeiling i := by
  obtain ⟨pc,entries⟩ := fields_run i x t
  rw [live] at pc
  have symbol := read_bound (by omega : 3 ≤ i+4) x (run (catalog i) x t).pos _ entries
  have table := table_bits i
  dsimp only
  rw [request_length]
  unfold requestCeiling
  omega

/-- An actual single-head fetch on any live guest request. The bound is
uniform in the raw input, its length, and the elapsed guest time. -/
theorem reachable_fetch (i : ℕ) (x : Word) (t r : ℕ) (live : (run (catalog i) x t).pc=r+2) :
    let s := run (catalog i) x t
    let c := readCell x s.pos s.writes
    let data := request (image (catalog i)) r c
    ∃u ≤ budget (requestCeiling i), (machine.run (machine.initial data []) u).control=.halt (scan data).1 ∧
      MachineReduction.Fresh machine output (scan data).2 (machine.run (machine.initial data []) u) ∧
      (parseInstruction (scan data).2).getD fallback=lookup (catalog i) r c := by
  let s := run (catalog i) x t
  let c := readCell x s.pos s.writes
  let data := request (image (catalog i)) r c
  obtain ⟨u,within,halt,fresh⟩ := native data
  have small : data.length ≤ requestCeiling i := reachable_request i x t r live
  refine ⟨u,within.trans ?_,halt,fresh,fetch _ _ _⟩
  simp only [budget_eq]
  gcongr

end PhysicalPnp.FixedSearchNativeLookup
