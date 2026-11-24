import PhysicalPnp.HistoryWriterAccess
import PhysicalPnp.HistoryWriterWires

/-! A length-indexed family of explicit single-tape writers for the complete
binary SAT reduction. One finite transition table covers every word at its
length. Both its number of states and its native running time are polynomial.
Constructing these finite tables on a single tape at varying input lengths
is a separate uniformity requirement. -/

namespace PhysicalPnp.HistoryWriter.Family

open Wires Access MachineReduction

def job : Wire n → Job
  | .inl b => (0, fun _=>.bit b)
  | .inr i => (i.val,id)

def jobs (p : List (Wire n)) : List Job := p.map job ++ [(0,fun _=>.delimiter)]

def ticks (p : List (Wire n)) := (program (jobs p) 0).length+1

def budget (n b : ℕ) := (b+1)*(2*n+2*(b+1)+2)+1

theorem ticks_le (p : List (Wire n)) (b : ℕ) (limit : p.length≤b) : ticks p≤budget n b := by
  have all (j : Job) (h : j∈jobs p) : j.1≤n := by
    simp only [jobs,List.mem_append,List.mem_map,List.mem_singleton] at h
    rcases h with ⟨v,_,rfl⟩ | rfl
    · cases v with
      | inl b => exact Nat.zero_le _
      | inr i => exact i.isLt.le
    · exact Nat.zero_le _
  have h := program_length (jobs p) 0 n all
  have size : (jobs p).length=p.length+1 := by simp [jobs]
  rw [size,Nat.zero_add] at h
  apply Nat.add_le_add_right (h.trans ?_)
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem raw_bit (x : Word) (i : Fin x.length) : layout x [] i.val = .bit x[i.val] := by
  have h : i.val<(x.map Mark.bit).length := by simp
  simp [layout,List.getElem?_append_left h,i.isLt]

theorem compiled (x : Word) (p : List (Wire x.length)) :
    let M := writer (jobs p)
    let c := M.run (M.initial x []) (ticks p)
    c.control=.halt true ∧ Fresh M (output (jobs p)) (p.map (value fun i=>x[i.val])) c := by
  apply emits
  simp only [jobs,List.map_append,List.map_map,List.map_cons,List.map_nil]
  congr 1
  apply List.map_congr_left
  intro i _
  cases i with
  | inl b => rfl
  | inr i => exact raw_bit x i

theorem size (p : List (Wire n)) :
    (writer (jobs p)).extraStates=4*ticks p ∧ (writer (jobs p)).workSymbols=16 := by
  constructor
  · exact Nat.mul_comm _ _
  · rfl

noncomputable def bitsPolynomial (k : ℕ) (s t : Polynomial ℕ) : Polynomial ℕ :=
  1+(2*(Polynomial.X+HistoryCNF.variablePolynomial k s t)+3)*
    (2*Polynomial.X+HistoryCNF.recordPolynomial k s t)

noncomputable def clock (k : ℕ) (s t : Polynomial ℕ) : Polynomial ℕ :=
  let b := bitsPolynomial k s t
  (b+1)*(2*Polynomial.X+2*(b+1)+2)+1

theorem clock_eq (k : ℕ) (s t : Polynomial ℕ) (n : ℕ) :
    (clock k s t).eval n=budget n (bound n k (s.eval n) (t.eval n)) := by
  simp [clock,bitsPolynomial,budget,bound,HistoryCNF.variableCount,HistoryCNF.recordBound,
    HistoryCNF.variablePolynomial,HistoryCNF.recordPolynomial]

/-- Quantifier order matters. The finite program depends on the length and
bounds. Its state table, clock and output description are shared by all words
at that length, including all no instances. -/
theorem histories (V : Machine) (e : V.device.State ≃ Fin k) (s t : Polynomial ℕ) (x : Word) :
    let p := plan V.device e x.length (s.eval x.length) (t.eval x.length)
    let M := writer (jobs p)
    let y := p.map (value (fun i=>x[i.val]))
    let u := ticks p
    u ≤ (clock k s t).eval x.length ∧ M.extraStates=4*u ∧ M.workSymbols=16 ∧
      (M.run (M.initial x []) u).control=.halt true ∧
      Fresh M (output (jobs p)) y (M.run (M.initial x []) u) ∧
      HistoryCNF.binarySATLanguage y=HistoryCNF.binarySATLanguage (BinarySATReduction.historyWord V e s t x) := by
  dsimp only
  rw [clock_eq]
  exact ⟨ticks_le _ _ (plan_bound _ _ _ _ _),(size _).1,(size _).2,(compiled x _).1,
    (compiled x _).2,language V e s t x⟩

end PhysicalPnp.HistoryWriter.Family
