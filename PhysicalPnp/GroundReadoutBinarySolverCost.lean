import PhysicalPnp.GroundReadoutBinarySolver

/-! An executable charged version of the binary-clause solver. Units count a
clause-record test, a Boolean operation, an indexed pair-table access, or a
list/vector visit or write. Each pair-table access reads two vector indices and
one four-entry Boolean record. The counters also charge table construction and
reconstruction. Arithmetic used to report the counters is outside this model. -/

namespace PhysicalPnp.GroundReadoutBinarySolver

open GroundReadoutBinary (Clause)

structure Meter (A : Type) where
  value : A
  steps : ℕ

private def andM (a b : Meter Bool) : Meter Bool := ⟨a.value && b.value,a.steps+b.steps+1⟩
private def orM (a b : Meter Bool) : Meter Bool := ⟨a.value || b.value,a.steps+b.steps+1⟩

/-- Stop when the first predicate is false, counting exactly the visited list cells. -/
private def scan (p : A → Meter Bool) : List A → Meter Bool
  | [] => ⟨true,0⟩
  | a::rest =>
    let hit := p a
    if hit.value then
      let tail := scan p rest
      ⟨tail.value,hit.steps+tail.steps+1⟩
    else ⟨false,hit.steps+1⟩

private theorem scan_value (p : A → Meter Bool) (l : List A) :
    (scan p l).value=l.all (fun i => (p i).value) := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : (p i).value <;> simp [scan,h,ih]

private theorem scan_steps (p : A → Meter Bool) (l : List A) (k : ℕ) (hp : ∀ i,(p i).steps ≤ k) :
    (scan p l).steps ≤ (k+1)*l.length := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    cases h : (p i).value <;> simp [scan,h,Nat.mul_add] <;> have := hp i <;> omega

private def fourM (f : Bool → Bool → Meter Bool) : Meter Four :=
  let ff := f false false
  let ft := f false true
  let tf := f true false
  let tt := f true true
  ⟨⟨ff.value,ft.value,tf.value,tt.value⟩,ff.steps+ft.steps+tf.steps+tt.steps+4⟩

/-- Materialize each metered entry exactly once. The cost accumulator reads
the stored counters, and the output retains the corresponding four bits. -/
private def tableM (live : Meter Bool) (f : Fin n → Fin n → Bool → Bool → Meter Bool) : Meter (Table n) :=
  let rows := Vector.ofFn fun i => Vector.ofFn fun j => fourM (f i j)
  ⟨⟨live.value,rows.map (fun row => row.map Meter.value)⟩,
    live.steps+1+n+n*n + ∑ i : Fin n, ∑ j : Fin n, (rows[i.val][j.val]).steps⟩

private theorem tableM_value (live : Meter Bool) (f : Fin n → Fin n → Bool → Bool → Meter Bool) :
    (tableM live f).value = table live.value (fun i j a b => (f i j a b).value) := by
  dsimp only [tableM,table]
  congr 1
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp [fourM,Four.make]

private theorem tableM_steps (live : Meter Bool) (f : Fin n → Fin n → Bool → Bool → Meter Bool) (k : ℕ)
    (hf : ∀ i j a b,(f i j a b).steps ≤ k) :
    (tableM live f).steps ≤ live.steps+1+n+n*n + n*n*(4*k+4) := by
  simp only [tableM,Vector.getElem_ofFn]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (4*k+4) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      change (f i j false false).steps + (f i j false true).steps +
        (f i j true false).steps + (f i j true true).steps + 4 ≤ _
      have := hf i j false false
      have := hf i j false true
      have := hf i j true false
      have := hf i j true true
      omega
    _ = _ := by simp [Nat.mul_assoc]

private def compileM (cs : List (Clause n)) : Meter (Table n) :=
  tableM ⟨true,0⟩ fun i j a b => scan (fun c => ⟨record i j a b c,1⟩) cs

private theorem compileM_value (cs : List (Clause n)) : (compileM cs).value=compile cs := by
  simp [compileM,tableM_value,compile,scan_value]

private theorem compileM_steps (cs : List (Clause n)) :
    (compileM cs).steps ≤ 32*(cs.length+1)*(n+1)^2 := by
  apply (tableM_steps _ _ (2*cs.length) (fun i j a b => scan_steps _ cs 1 (fun _ => le_rfl))).trans
  dsimp
  nlinarith [Nat.zero_le (n^2*cs.length),Nat.zero_le (n*cs.length),Nat.zero_le (n^2)]

private def getM (T : Table n) (i j : Fin n) (a b : Bool) : Meter Bool := ⟨atPair T i j a b,1⟩

private def permitsM (T : Table (n+1)) (i : Fin n) (a b : Bool) : Meter Bool :=
  andM (andM (getM T 0 0 b b) (getM T 0 i.succ b a)) (getM T i.succ 0 a b)

private def cellM (T : Table (n+1)) (i j : Fin n) (a c : Bool) : Meter Bool :=
  let bothM b := andM (permitsM T i a b) (permitsM T j c b)
  andM (getM T i.succ j.succ a c) (orM (bothM false) (bothM true))

private def forgetM (T : Table (n+1)) : Meter (Table n) :=
  tableM (andM ⟨T.live,1⟩ (orM (getM T 0 0 false false) (getM T 0 0 true true))) (cellM T)

private theorem forgetM_value (T : Table (n+1)) : (forgetM T).value=forget T := by
  rw [forgetM,tableM_value]
  rfl

private theorem forgetM_steps (T : Table (n+1)) : (forgetM T).steps ≤ 6+n+105*n*n := by
  apply (tableM_steps _ (cellM T) 25 (fun _ _ _ _ => le_rfl)).trans
  change 5+1+n+n*n+n*n*(4*25+4) ≤ _
  nlinarith

/-- The candidate scan charges for reading each tested tail bit as well as
checking its three compatibility entries. Construction of the index list is
charged separately in the reconstruction step. -/
private def fitsM (T : Table (n+1)) (v : Vector Bool n) : Meter Bool :=
  andM (getM T 0 0 false false) (scan (fun i =>
    let a := permitsM T i (read v i) false
    ⟨a.value,a.steps+1⟩) (List.finRange n))

private theorem fitsM_value (T : Table (n+1)) (v : Vector Bool n) : (fitsM T v).value=fits T false v := by
  simp only [fitsM,andM,scan_value]
  rfl

private theorem fitsM_steps (T : Table (n+1)) (v : Vector Bool n) : (fitsM T v).steps ≤ 2+7*n := by
  have scan_bound := scan_steps (fun i =>
    let a := permitsM T i (read v i) false
    ⟨a.value,a.steps+1⟩) (List.finRange n) 6 (fun _ => le_rfl)
  rw [List.length_finRange] at scan_bound
  change 1+_+1 ≤ _
  omega

/-- One recursive call per pivot. Saved projected tables and returned bit
vectors contain materialized data throughout. -/
private def trace : (n : ℕ) → Table n → Meter (Option (Vector Bool n))
  | 0,T => ⟨run 0 T,1⟩
  | n+1,T =>
    let small := forgetM T
    let tail := trace n small.value
    match tail.value with
    | none => ⟨none,small.steps+tail.steps+1⟩
    | some v =>
      let trial := fitsM T v
      ⟨some (cons (!trial.value) v),small.steps+tail.steps+trial.steps+2*n+4⟩

private theorem trace_value (n : ℕ) (T : Table n) : (trace n T).value = run n T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trace,forgetM_value,ih,run]
    cases h : run n (forget T) with
    | none => rfl
    | some v =>
      change some (cons (!(fitsM T v).value) v)=some (cons (choose T v) v)
      rw [fitsM_value,choose]
      cases fits T false v <;> rfl

private theorem trace_steps (n : ℕ) (T : Table n) : (trace n T).steps ≤ 128*(n+1)^3 := by
  induction n with
  | zero => change 1 ≤ 128*(0+1)^3; decide
  | succ n ih =>
    have small := forgetM_steps T
    have tail := ih (forgetM T).value
    unfold trace
    dsimp only
    split
    · nlinarith [Nat.zero_le (n^2)]
    · next v hv =>
      have trial := fitsM_steps T v
      nlinarith [Nat.zero_le (n^2)]

/-- The metered solver produces the assignment as well as the access count. -/
def metered (cs : List (Clause n)) : Meter (Option (Vector Bool n)) :=
  let initial := compileM cs
  let result := trace n initial.value
  ⟨result.value,initial.steps+result.steps⟩

theorem metered_solve (cs : List (Clause n)) : (metered cs).value=solve cs := by
  simp [metered,trace_value,compileM_value,solve]

def work (cs : List (Clause n)) := (metered cs).steps

theorem work_bound (cs : List (Clause n)) :
    work cs ≤ 32*(cs.length+1)*(n+1)^2 + 128*(n+1)^3 :=
  Nat.add_le_add (compileM_steps cs) (trace_steps n (compileM cs).value)

/-- Boolean entries of all pair tables, including the initial table. Each
pivot removes one row and one column before allocating the next table. -/
def entries : ℕ → ℕ
  | 0 => 0
  | n+1 => 4*(n+1)^2+entries n

theorem entries_count (n : ℕ) : 3*entries n=2*n*(n+1)*(2*n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [entries,Nat.mul_add,ih]; ring

theorem entries_bound (n : ℕ) : entries n ≤ 4*n^3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [entries]
    nlinarith [Nat.zero_le (n^2)]

end PhysicalPnp.GroundReadoutBinarySolver
