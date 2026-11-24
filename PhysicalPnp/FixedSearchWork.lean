import PhysicalPnp.FixedSearchMeter

/-! Run the same checked search with explicit counters. Each serialized
question is charged at its actual length. The interpreter charges its
control tests, list inspections and original-tape probes. The scheduler
stops at the first verified assignment exactly as in the original search. -/
namespace PhysicalPnp.FixedSearch.Work

open Std.Sat

def choices (tab : Program.Table) (u : ℕ) (F : CNF (Fin d)) : List (Fin d) → Word × ℕ
  | [] => ([],0)
  | i::is =>
    let q := HistoryCNF.serialize (pin F i false)
    let guest := Program.measuredRun tab q u
    let b := !(guest.1.pc == 1)
    let tail := choices tab u (pin F i b) is
    (b :: tail.1,q.length+guest.2+tail.2)

theorem choices_trace (tab : Program.Table) (u : ℕ) (F : CNF (Fin d)) (is : List (Fin d)) :
    (choices tab u F is).1 = (choose (Program.answer tab u) F is).bits ∧
    (choices tab u F is).2 = ((choose (Program.answer tab u) F is).queries.map
      (fun q => q.length + (Program.measuredRun tab q u).2)).sum := by
  induction is generalizing F with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    let q := HistoryCNF.serialize (pin F i false)
    have head := (Program.run_result tab q u).1
    have rest := ih (pin F i (!(Program.answer tab u q)))
    simp only [choices,choose,List.map_cons,List.sum_cons,Program.answer] at rest ⊢
    dsimp only [q] at head rest
    simp only [head,rest.1,rest.2,and_self]

def attempt (tab : Program.Table) (u : ℕ) (x : Word) : Option Word × ℕ :=
  match SpectralRawFormula.parse x with
  | none => (none,0)
  | some p =>
    let path := choices tab u p.formula (List.finRange p.names.length)
    (if p.formula.eval (assignment path.1) then some path.1 else none,path.2)

theorem attempt_result (tab : Program.Table) (u : ℕ) (x : Word) :
    (attempt tab u x).1 = trial (Program.answer tab u) x := by
  cases h : SpectralRawFormula.parse x with
  | none => simp [attempt,trial,h]
  | some p => simp [attempt,trial,h,(choices_trace ..).1]

private theorem total_le {xs : List α} {f : α → ℕ} {b : ℕ} (cap : ∀ i ∈ xs, f i ≤ b) :
    (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (cap a (by simp)) (ih (fun i hi => cap i (by simp [hi])))).trans_eq (Nat.add_comm ..)

def perQuery (n t : ℕ) := querySize n + t*(2*t+7)

theorem attempt_bound (i u t : ℕ) (x : Word) (listed : i ≤ t) (time : u ≤ t) :
    (attempt (catalog i) u x).2 ≤ x.length*perQuery x.length t := by
  cases parsed : SpectralRawFormula.parse x with
  | none => simp [attempt,parsed]
  | some p =>
    obtain ⟨names,_,_⟩ := SpectralRawFormula.parameter_bounds x p parsed
    have total := input_bound x p parsed
    have size := catalog_volume i
    let ask := Program.answer (catalog i) u
    let is := List.finRange p.names.length
    rw [attempt,parsed,(choices_trace ..).2]
    refine (total_le (b:=perQuery x.length t) ?_).trans ?_
    · intro q issued
      have raw := query_bound ask p.formula is q issued
      have short : q.length ≤ querySize x.length := raw.trans (by simpa [is] using total)
      have work := (Program.run_result (catalog i) q u).2.2
      exact Nat.add_le_add short (work.trans (Nat.mul_le_mul time (by omega)))
    · apply Nat.mul_le_mul_right
      rw [(counts ..).2,List.length_finRange]
      exact names

def seek (f : α → Option Word × ℕ) : List α → Option Word × ℕ
  | [] => (none,0)
  | i::is =>
    let current := f i
    match current.1 with
    | some w => (some w,current.2)
    | none =>
      let rest := seek f is
      (rest.1,current.2+rest.2)

theorem seek_result (f : α → Option Word × ℕ) (xs : List α) :
    (seek f xs).1 = xs.findSome? (fun i => (f i).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : (f a).1 <;> simp [seek,h,List.findSome?,ih]

theorem seek_bound (f : α → Option Word × ℕ) (xs : List α) (c : ℕ) (h : ∀ a∈xs,(f a).2 ≤ c) :
    (seek f xs).2 ≤ xs.length*c := by
  induction xs with
  | nil => simp [seek]
  | cons a xs ih =>
    have head := h a (by simp)
    have tail := ih (fun j mem => h j (by simp [mem]))
    cases v : (f a).1 <;> simp [seek,v,Nat.succ_mul] <;> omega

def round (u : ℕ) (x : Word) := seek (fun i => attempt (catalog i) u x) (List.range (u+1))
def measured (t : ℕ) (x : Word) := seek (fun u => round u x) (List.range (t+1))

@[simp] theorem round_result (u : ℕ) (x : Word) : (round u x).1 = stage u x := by
  simp [round,stage,seek_result,attempt_result]

theorem agrees (t : ℕ) (x : Word) : (measured t x).1 = search t x := by
  simp [measured,search,seek_result]

def limit (n t : ℕ) := (t+1)^2*n*perQuery n t

theorem bound (t : ℕ) (x : Word) : (measured t x).2 ≤ limit x.length t := by
  have rounds (u : ℕ) (hu : u ∈ List.range (t+1)) :
      (round u x).2 ≤ (t+1)*(x.length*perQuery x.length t) := by
    have time := List.mem_range.mp hu
    apply (seek_bound _ _ (x.length*perQuery x.length t) (fun i hi =>
      attempt_bound i u t x (by have := List.mem_range.mp hi; omega) (by omega))).trans
    simp only [List.length_range]
    exact Nat.mul_le_mul_right _ (by omega)
  have all := seek_bound _ _ _ rounds
  simpa only [measured,limit,List.length_range,sq,Nat.mul_assoc] using all

noncomputable def polynomial (p : Polynomial ℕ) : Polynomial ℕ :=
  (p+1)^2*Polynomial.X*(queryPolynomial+p*(2*p+7))

theorem finite_charge (p : Polynomial ℕ) (x : Word) :
    (measured (p.eval x.length) x).2 ≤ (polynomial p).eval x.length := by
  simpa [polynomial,limit,perQuery] using bound (p.eval x.length) x

end PhysicalPnp.FixedSearch.Work
