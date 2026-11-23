import PhysicalPnp.ClauseProductMean

/-! Derandomize a product bias by fixing one coordinate at a time. The
remaining biases live in a vector. A zero or one is kept without a query;
an interior coordinate compares its two actual child means. -/
namespace PhysicalPnp.ClauseProductMean

open LocalReferenceSpin (Formula)

def digit (b : Bool) : ℚ := if b then 1 else 0
def point (a : Fin n → Bool) : Fin n → ℚ := fun i => digit (a i)

theorem mass_point (a x : Fin n → Bool) : mass (point a) x = if x=a then 1 else 0 := by
  by_cases h : x=a
  · subst x
    have one (i : Fin n) : bitMass (point a i) (a i)=1 := by cases b : a i <;> simp [point,digit,bitMass,b]
    simp [mass,one]
  · obtain ⟨i,hi⟩ : ∃ i, x i≠a i := by simpa [funext_iff] using h
    have zero : bitMass (point a i) (x i)=0 := by
      cases b : x i <;> cases d : a i <;> simp_all [point,digit,bitMass]
    rw [mass,Finset.prod_eq_zero (Finset.mem_univ i) zero,if_neg h]

theorem mean_point (F : Formula n) (a : Fin n → Bool) :
    mean F (point a) = (EqualityChainCut.violations F a:ℚ) := by
  simp [mean_eq,mass_point,ite_mul]

def read (q : Vector ℚ n) (i : Fin n) : ℚ := q[i.val]

private theorem write_eq (q : Vector ℚ n) (i : Fin n) (v : ℚ) :
    read (q.set i.val v) = Function.update (read q) i v := by
  funext j
  by_cases h : j=i
  · subst j; simp [read]
  · have ne : i.val≠j.val := fun eq=> h (Fin.ext eq.symm)
    simp [read,ne,h]

private def pinned (v : ℚ) := v=0 ∨ v=1
private instance (v : ℚ) : Decidable (pinned v) := inferInstanceAs (Decidable (_ ∨ _))

/-- A tie selects false. Each comparison evaluates the two endpoint means. -/
def choose (F : Formula n) (q : Vector ℚ n) (i : Fin n) : Bool :=
  decide (mean F (Function.update (read q) i 1) < mean F (Function.update (read q) i 0))

structure Result (n : ℕ) where
  biases : Vector ℚ n
  queries : ℕ
  deriving Repr

def step (F : Formula n) (q : Vector ℚ n) (i : Fin n) : Result n :=
  if pinned (read q i) then ⟨q,0⟩ else ⟨q.set i.val (digit (choose F q i)),2⟩

private theorem step_pinned (F : Formula n) (q : Vector ℚ n) (i : Fin n) :
    pinned (read (step F q i).biases i) := by
  by_cases h : pinned (read q i)
  · simp [step,h]
  · simp only [step,if_neg h,write_eq,Function.update_self]
    cases b : choose F q i <;> simp [digit,pinned]

private theorem step_keeps (F : Formula n) (q : Vector ℚ n) (i j : Fin n) (hj : pinned (read q j)) :
    read (step F q i).biases j = read q j := by
  by_cases h : pinned (read q i)
  · simp [step,h]
  · have ne : j≠i := fun e => h (e ▸ hj)
    simp [step,h,write_eq,ne]

private theorem step_bounds (F : Formula n) (q : Vector ℚ n) (i : Fin n) (hq : Bounds (read q)) :
    Bounds (read (step F q i).biases) := by
  intro j
  by_cases pin : pinned (read q i)
  · simpa [step,pin] using hq j
  · by_cases eq : j=i
    · subst j
      cases ch : choose F q i <;> simp [step,pin,write_eq,ch,digit]
    · simpa [step,pin,write_eq,eq] using hq j

theorem step_mean_le (F : Formula n) (q : Vector ℚ n) (i : Fin n) (hq : Bounds (read q)) :
    mean F (read (step F q i).biases) ≤ mean F (read q) := by
  by_cases h : pinned (read q i)
  · simp [step,h]
  · let low := mean F (Function.update (read q) i 0)
    let high := mean F (Function.update (read q) i 1)
    have mix : mean F (read q)=(1-read q i)*low+read q i*high := mean_affine ..
    by_cases ch : high<low
    · have flag : choose F q i=true := decide_eq_true ch
      have pos := mul_nonneg (sub_nonneg.mpr (hq i).2) (sub_nonneg.mpr ch.le)
      simpa [step,h,flag,digit,write_eq,high] using (show high≤mean F (read q) by linarith)
    · have flag : choose F q i=false := decide_eq_false ch
      have pos := mul_nonneg (hq i).1 (sub_nonneg.mpr (le_of_not_gt ch))
      simpa [step,h,flag,digit,write_eq,low] using (show low≤mean F (read q) by linarith)

def run (F : Formula n) : List (Fin n) → Vector ℚ n → Result n
  | [],q => ⟨q,0⟩
  | i::is,q =>
    let first := step F q i
    let tail := run F is first.biases
    ⟨tail.biases,first.queries+tail.queries⟩

private theorem run_keeps (F : Formula n) (is : List (Fin n)) (q : Vector ℚ n) (j : Fin n)
    (hj : pinned (read q j)) : read (run F is q).biases j=read q j := by
  induction is generalizing q with
  | nil => rfl
  | cons i is ih =>
    have same := step_keeps F q i j hj
    exact (ih _ (same ▸ hj)).trans same

private theorem run_sets (F : Formula n) (is : List (Fin n)) (q : Vector ℚ n) (j : Fin n)
    (member : j∈is) : pinned (read (run F is q).biases j) := by
  induction is generalizing q with
  | nil => contradiction
  | cons i is ih =>
    rcases List.mem_cons.mp member with eq|later
    · subst j
      have pin := step_pinned F q i
      simpa only [run,run_keeps F is _ i pin] using pin
    · exact ih _ later

private theorem run_le (F : Formula n) (is : List (Fin n)) (q : Vector ℚ n) (hq : Bounds (read q)) :
    mean F (read (run F is q).biases) ≤ mean F (read q) := by
  induction is generalizing q with
  | nil => rfl
  | cons i is ih => exact (ih _ (step_bounds F q i hq)).trans (step_mean_le F q i hq)

theorem run_queries (F : Formula n) (is : List (Fin n)) (q : Vector ℚ n) :
    (run F is q).queries ≤ 2*is.length := by
  induction is generalizing q with
  | nil => simp [run]
  | cons i is ih =>
    have tail := ih (step F q i).biases
    have head : (step F q i).queries≤2 := by unfold step; split <;> norm_num
    simp only [run,List.length_cons,Nat.mul_succ]
    omega

def rounded (F : Formula n) (p : Fin n → ℚ) := run F (List.finRange n) (Vector.ofFn p)

theorem query_count (F : Formula n) (p : Fin n → ℚ) : (rounded F p).queries ≤ 2*n := by
  simpa [rounded] using run_queries F (List.finRange n) (Vector.ofFn p)

/-- Materialize all output bits once. -/
def witness (F : Formula n) (p : Fin n → ℚ) : Vector Bool n :=
  let table := (rounded F p).biases
  Vector.ofFn (fun i => decide (read table i=1))

def decode (F : Formula n) (p : Fin n → ℚ) : Fin n → Bool :=
  let answer := witness F p
  fun i => answer[i.val]

private theorem decoded_point (F : Formula n) (p : Fin n → ℚ) :
    point (decode F p) = read (rounded F p).biases := by
  funext i
  have done : pinned (read (rounded F p).biases i) := run_sets F _ _ i (List.mem_finRange i)
  rcases done with zero | one
  · simp [point,digit,decode,witness,zero]
  · simp [point,digit,decode,witness,one]

theorem decode_energy_le (F : Formula n) (p : Fin n → ℚ) (bounds : Bounds p) :
    (EqualityChainCut.violations F (decode F p) : ℚ) ≤ mean F p := by
  rw [← mean_point, decoded_point]
  have init : read (Vector.ofFn p)=p := by funext i; simp [read]
  have start : Bounds (read (Vector.ofFn p)) := by rwa [init]
  simpa [rounded,init] using run_le F (List.finRange n) (Vector.ofFn p) start

theorem decode_fixed (F : Formula n) (p : Fin n → ℚ) (i : Fin n) (b : Bool) (given : p i=digit b) :
    decode F p i=b := by
  have initial : read (Vector.ofFn p) i=digit b := by simpa [read] using given
  have pin : pinned (read (Vector.ofFn p) i) := by rw [initial]; cases b <;> simp [pinned,digit]
  have result : read (rounded F p).biases i=digit b :=
    (run_keeps F (List.finRange n) (Vector.ofFn p) i pin).trans initial
  cases b <;> simp [decode,witness,result,digit]

theorem decode_support (F : Formula n) (p : Fin n → ℚ) (bounds : Bounds p) :
    0<mass p (decode F p) := by
  apply Finset.prod_pos
  intro i _
  cases bit : decode F p i with
  | false =>
    apply sub_pos.mpr
    apply lt_of_le_of_ne (bounds i).2
    intro eq
    exact Bool.noConfusion (bit.symm.trans (decode_fixed F p i true eq))
  | true =>
    apply lt_of_le_of_ne (bounds i).1
    intro eq
    exact Bool.noConfusion (bit.symm.trans (decode_fixed F p i false eq.symm))

theorem decode_model (F : Formula n) (p : Fin n → ℚ) (bounds : Bounds p) (small : mean F p<1) :
    F.eval (decode F p)=true := by
  apply (EqualityChainCut.zero_violations ..).mp
  have lt : EqualityChainCut.violations F (decode F p)<1 := by exact_mod_cast (decode_energy_le F p bounds).trans_lt small
  omega

theorem decode_cut (F : Formula n) (p : Fin n → ℚ) (bounds : Bounds p) (small : mean F p<1) :
    IsingImprovement.weight F (EqualityChainCut.candidate F (decode F p)) = -2 := by
  rw [EqualityChainCut.candidate_weight,(EqualityChainCut.zero_violations ..).mpr (decode_model F p bounds small)]
  decide

end PhysicalPnp.ClauseProductMean
