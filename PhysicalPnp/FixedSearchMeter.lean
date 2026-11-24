import PhysicalPnp.FixedSearchRace

/-! Executable accounting for the program interpreter. Charge one control
inspection per tick, one per list node inspected in a table or write log,
and one original-tape probe when the write log runs out. -/
namespace PhysicalPnp.FixedSearch.Program

def fetch : List α → ℕ → Option α × ℕ
  | [],_ => (none,0)
  | a::_,0 => (some a,1)
  | _::rest,j+1 => let p := fetch rest j; (p.1,p.2+1)

theorem fetch_result (xs : List α) (i : ℕ) : (fetch xs i).1 = xs[i]? ∧ (fetch xs i).2 ≤ xs.length := by
  induction xs generalizing i with
  | nil => simp [fetch]
  | cons x xs ih =>
    cases i with
    | zero => simp [fetch]
    | succ i => simpa [fetch] using ih i

def volume (tab : Table) := tab.length + (tab.map List.length).sum

def measuredLookup (tab : Table) (q s : ℕ) : Instruction × ℕ :=
  let a := fetch tab q
  let b := fetch (a.1.getD []) s
  (b.1.getD fallback,a.2+b.2)

private theorem row_length (rows : Table) (r : List Instruction) (h : r ∈ rows) :
    r.length ≤ (rows.map List.length).sum := by
  induction rows with
  | nil => contradiction
  | cons a rows ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · simp
    · simp only [List.map_cons,List.sum_cons]; exact (ih tail).trans (Nat.le_add_left ..)

theorem lookup_result (tab : Table) (q s : ℕ) : (measuredLookup tab q s).1 = lookup tab q s ∧
    (measuredLookup tab q s).2 ≤ volume tab := by
  obtain ⟨a,ca⟩ := fetch_result tab q
  obtain ⟨b,cb⟩ := fetch_result ((fetch tab q).1.getD []) s
  have cap : ((fetch tab q).1.getD []).length ≤ (tab.map List.length).sum := by
    rw [a]
    cases h : tab[q]? with
    | none => exact Nat.zero_le _
    | some r => exact row_length tab r (List.mem_of_getElem? h)
  exact ⟨by unfold measuredLookup lookup; dsimp only; rw [b,a], Nat.add_le_add ca (cb.trans cap)⟩

def measuredRead (x : Word) (i : ℤ) : List (ℤ × ℕ) → ℕ × ℕ
  | [] => ((ConeLoader.markIndex (layout x [] i)).val,1)
  | (j,s)::rest => if i=j then (s,1) else
    let a := measuredRead x i rest
    (a.1,a.2+1)

theorem read_result (x : Word) (i : ℤ) (w : List (ℤ × ℕ)) :
    (measuredRead x i w).1 = readCell x i w ∧ (measuredRead x i w).2 ≤ w.length+1 := by
  induction w with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons js w ih =>
    by_cases same : i=js.1 <;> simp [measuredRead,readCell,same,ih] at *

def measuredStep (tab : Table) (x : Word) (s : State) : State × ℕ :=
  match s.pc with
  | 0 | 1 => (s,1)
  | q+2 =>
    let r := measuredRead x s.pos s.writes
    let a := measuredLookup tab q r.1
    (⟨a.1.next,s.pos+a.1.move.offset,(s.pos,a.1.write)::s.writes⟩,r.2+a.2+1)

theorem step_result (tab : Table) (x : Word) (s : State) :
    (measuredStep tab x s).1 = step tab x s ∧ (measuredStep tab x s).2 ≤ s.writes.length+volume tab+2 ∧
    (step tab x s).writes.length ≤ s.writes.length+1 := by
  rcases h : s.pc with _ | _ | q
  · simp [measuredStep,step,h]
  · simp [measuredStep,step,h]
  · obtain ⟨v,c⟩ := read_result x s.pos s.writes
    obtain ⟨a,b⟩ := lookup_result tab q (measuredRead x s.pos s.writes).1
    rw [v] at a b
    simp only [measuredStep,step,h,a,v,List.length_cons,le_refl,and_true,true_and]
    omega

def measuredRun (tab : Table) (x : Word) : ℕ → State × ℕ
  | 0 => (initial,0)
  | u+1 =>
    let prev := measuredRun tab x u
    let here := measuredStep tab x prev.1
    (here.1,prev.2+here.2)

theorem run_result (tab : Table) (x : Word) (u : ℕ) :
    (measuredRun tab x u).1 = run tab x u ∧ (run tab x u).writes.length ≤ u ∧
    (measuredRun tab x u).2 ≤ u*(u+volume tab+2) := by
  induction u with
  | zero => exact ⟨rfl,le_rfl,by simp [measuredRun]⟩
  | succ u ih =>
    obtain ⟨erases,space,work⟩ := ih
    obtain ⟨next,increment,writes⟩ := step_result tab x (run tab x u)
    refine ⟨by simp only [measuredRun,erases,next,run],writes.trans (Nat.succ_le_succ space),?_⟩
    simp only [measuredRun,erases]
    exact (Nat.add_le_add work (increment.trans (by omega))).trans
      (show u*(u+volume tab+2)+(u+volume tab+2) ≤ (u+1)*(u+1+volume tab+2) by
        rw [←Nat.succ_mul]; exact Nat.mul_le_mul_left _ (by omega))

theorem decoded_volume (data : Word) : volume (decode data) ≤ data.length := by
  cases h : HistoryCNF.parse data with
  | none => simp [decode,h,volume]
  | some F =>
    obtain ⟨src,rfl,rfl⟩ := (BinarySATRaw.parse_iff ..).mp h
    rw [SpectralRawFormula.code_length]
    simp only [volume,decode,BinarySATRaw.parse_code,Option.getD_some,List.length_map,List.map_map,
      BinarySATRaw.meaning,Function.comp_def]
    change src.length + (src.map List.length).sum ≤ _
    omega

end PhysicalPnp.FixedSearch.Program

namespace PhysicalPnp.FixedSearch

theorem catalog_volume (i : ℕ) : Program.volume (catalog i) ≤ i+5 := by
  rcases i with _ | _ | j
  · decide
  · decide
  · have h := OracleCantorCode.length_le (OracleCantorCode.unrank j)
    rw [OracleCantorCode.rank_unrank] at h
    exact ((Program.decoded_volume _).trans h).trans (by omega)

end PhysicalPnp.FixedSearch
