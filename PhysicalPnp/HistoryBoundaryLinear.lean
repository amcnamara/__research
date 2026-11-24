import PhysicalPnp.HistoryBoundaryCorrelations

/-! Exploit the correlations that independent-site propagation missed.
For every XOR history, at every depth, the empty witness and one input
per possible active witness bit suffice for the ordinary parsed SAT answer. -/
namespace PhysicalPnp.HistoryBoundaryCorrelations

/-- Additivity is preserved with overlapping light cones. Identical
copies of a signal cancel when they meet. -/
theorem linear (u v : ℤ → Bool) (t : ℕ) (i : ℤ) :
    evolve xorRule (fun j => u j ^^ v j) t i = (evolve xorRule u t i ^^ evolve xorRule v t i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [evolve,tickLine,xorRule,ih]
    cases evolve xorRule u t (i-1) <;> cases evolve xorRule v t (i-1) <;>
      cases evolve xorRule u t (i+1) <;> cases evolve xorRule v t (i+1) <;> rfl

private def asBit : Mark → Bool | .bit b => b | _ => false
def point (j : ℕ) (i : ℤ) : Bool := decide (i = (j:ℤ))

private theorem append_cell (marks : List Mark) (b : Bool) (j : ℕ) :
    asBit ((marks++[.bit b])[j]?.getD .blank) =
      (asBit (marks[j]?.getD .blank) ^^ (decide (j=marks.length) && b)) := by
  rcases lt_trichotomy j marks.length with before | rfl | after
  · simp [List.getElem?_append_left before,before.ne]
  · simp [List.getElem?_append_right,asBit]
  · have extra : (marks++[Mark.bit b]).length ≤ j := by simp; omega
    simp [List.getElem?_eq_none extra,List.getElem?_eq_none after.le,after.ne',asBit]

private theorem append_load (x z : Word) (b : Bool) (i : ℤ) :
    Verification.loadPair device x (z++[b]) i =
      (Verification.loadPair device x z i ^^ (point (x.length+1+z.length) i && b)) := by
  cases i with
  | negSucc j => simp [Verification.loadPair,layout,device,point]; omega
  | ofNat j =>
    have cell := append_cell ((x.map Mark.bit ++ [.delimiter]) ++ z.map Mark.bit) b j
    have aligned : (j:ℤ) = (x.length:ℤ)+1+z.length ↔ j = x.length+(z.length+1) := by omega
    simpa [Verification.loadPair,layout,device,point,asBit,not_lt.mpr (Int.natCast_nonneg j),List.append_assoc,aligned]
      using cell

def verdict (x z : Word) (time : ℕ) := evolve xorRule (Verification.loadPair device x z) time 0

private theorem append_zero (x z : Word) (time : ℕ) : verdict x (z++[false]) time = verdict x z time := by
  have load : Verification.loadPair device x (z++[false]) = Verification.loadPair device x z := by
    funext i; simp [append_load]
  simp [verdict,load]

private theorem zeros (x : Word) (j time : ℕ) : verdict x (List.replicate j false) time = verdict x [] time := by
  induction j with
  | zero => rfl
  | succ j ih => rwa [List.replicate_succ',append_zero]

private theorem append_one (x z : Word) (time : ℕ) :
    verdict x (z++[true]) time = (verdict x z time ^^ evolve xorRule (point (x.length+1+z.length)) time 0) := by
  have row : Verification.loadPair device x (z++[true]) =
      fun i => Verification.loadPair device x z i ^^ point (x.length+1+z.length) i := by
    funext i; simp [append_load]
  rw [verdict,row,linear,verdict]

def one (j : ℕ) : Word := List.replicate j false ++ [true]

private theorem single (x : Word) (j time : ℕ) : verdict x (one j) time =
    (verdict x [] time ^^ evolve xorRule (point (x.length+1+j)) time 0) := by
  simp [one,append_one,zeros]

private theorem detects (x z : Word) (t : ℕ) (base : verdict x [] t=false) (yes : verdict x z t=true) :
    ∃ j < z.length, verdict x (one j) t=true := by
  induction z using List.reverseRecOn with
  | nil => simp [base] at yes
  | append_singleton z b ih =>
    by_cases old : verdict x z t=true
    · obtain ⟨j,lt,hit⟩ := ih old
      exact ⟨j,by simp; omega,hit⟩
    · cases b with
      | false => exact False.elim (old ((append_zero x z t) ▸ yes))
      | true =>
        rw [append_one,Bool.eq_false_iff.mpr old,Bool.false_xor] at yes
        exact ⟨z.length,by simp,by rwa [single,base,Bool.false_xor]⟩

def tests (w : ℕ) : List Word := [] :: (List.range w).map one

theorem search (x : Word) (w d : ℕ) :
    (tests w).any (fun z => verdict x z d) = true ↔ ∃ z : Word, z.length≤w ∧ verdict x z d=true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨z,ins,hit⟩
    by_cases empty : z=[]
    · exact ⟨z,by simp [empty],hit⟩
    · obtain ⟨j,bound,rfl⟩ := List.mem_map.mp ((List.mem_cons.mp ins).resolve_left empty)
      exact ⟨one j,by simpa [one] using List.mem_range.mp bound,hit⟩
  · rintro ⟨z,short,hit⟩
    by_cases base : verdict x [] d=true
    · exact ⟨[],List.mem_cons_self,base⟩
    · obtain ⟨j,lt,ok⟩ := detects x z d (Bool.eq_false_iff.mpr base) hit
      exact ⟨one j,List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr (lt.trans_le short))),ok⟩

private def trajectory (x z : Word) (d : ℕ) : Bool × ℕ :=
  let run := contract xorRule d (segment (Verification.loadPair device x z) (0-(d:ℤ)) (2*d+1))
  (run.1.head?.getD false,run.2)

private theorem cost (x z : Word) (d : ℕ) : trajectory x z d = (verdict x z d,d^2) := by
  rw [trajectory,contract_cone]; rfl

/-- Counts the rule calls in all w+1 runs, including every update on blank
cells. The source word and the publicly specified XOR rule are available. -/
def evaluate (x : Word) (w d : ℕ) : Bool × ℕ :=
  let runs := (tests w).map (fun z => trajectory x z d)
  (runs.any Prod.fst,(runs.map Prod.snd).sum)

theorem evaluates_file (x : Word) (w d z : ℕ) (width : d=x.length+w+z) :
    let file := HistoryWriter.Logical.file device labels x w d z
    evaluate x w d = (HistoryCNF.binarySATLanguage file,(w+1)*d^2) := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [evaluate,List.any_map,Function.comp_def,cost,search,HistoryCNF.binarySATLanguage_correct,
      HistoryWriter.Logical.sat_iff _ _ _ _ _ _ width,HistoryCNF.encode_sat_iff]
    rfl
  · simp [evaluate,cost,List.map_map,Function.comp_def,tests,Nat.add_mul,Nat.add_comm]

end PhysicalPnp.HistoryBoundaryCorrelations
