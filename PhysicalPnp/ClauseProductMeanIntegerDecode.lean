import PhysicalPnp.ClauseProductMeanInteger
import PhysicalPnp.ClauseProductMeanDecode

/-! Conditional-expectation decoding by comparisons of integer numerators.
Every endpoint update keeps the original denominator. -/
namespace PhysicalPnp.ClauseProductMeanInteger

open LocalReferenceSpin (Formula)
open private write_eq pinned from PhysicalPnp.ClauseProductMeanDecode

def read (q : Vector ℕ n) (i : Fin n) := q[i.val]

private def field (D : ℕ) (q : Vector ℕ n) := Vector.ofFn (bias D (read q))

private theorem field_read (D : ℕ) (q : Vector ℕ n) :
    ClauseProductMean.read (field D q)=bias D (read q) := by
  funext i
  simp [ClauseProductMean.read,field]

private theorem read_set (q : Vector ℕ n) (i : Fin n) (v : ℕ) :
    read (q.set i.val v) = Function.update (read q) i v := by
  funext j
  by_cases h : j=i
  · subst j; simp [read]
  · have ne : i.val≠j.val := fun eq=>h (Fin.ext eq.symm)
    simp [read,ne,h]

private theorem set_bound (u : Fin n→ℕ) (i : Fin n) (x D : ℕ) (hu : ∀j,u j≤D) (hx : x≤D) (j : Fin n) :
    Function.update u i x j ≤ D := by
  by_cases eq : j=i
  · subst j; simpa using hx
  · simpa [eq] using hu j

private theorem bias_set (D : ℕ) (u : Fin n→ℕ) (i : Fin n) (v : ℕ) :
    bias D (Function.update u i v) = Function.update (bias D u) i ((v:ℚ)/D) := by
  funext j
  by_cases h : j=i
  · subst j; simp [bias]
  · simp [bias,h]

def endpoint (D : ℕ) (b : Bool) := if b then D else 0

private theorem field_set (D : ℕ) (pos : 0<D) (q : Vector ℕ n) (i : Fin n) (b : Bool) :
    field D (q.set i.val (endpoint D b)) = (field D q).set i.val (ClauseProductMean.digit b) := by
  have nz : (D:ℚ)≠0 := by exact_mod_cast pos.ne'
  have val : ((endpoint D b:ℕ):ℚ)/D=ClauseProductMean.digit b := by
    cases b
    · simp [endpoint,ClauseProductMean.digit]
    · exact div_self nz
  apply Vector.ext
  intro k hk
  change ClauseProductMean.read _ ⟨k,hk⟩=ClauseProductMean.read _ ⟨k,hk⟩
  rw [field_read,read_set,bias_set,val,write_eq,field_read]

structure Comparison where
  one : Bool
  reads : ℕ
  products : ℕ
  additions : ℕ
  deriving Repr

def compareChildren (F : Formula n) (D : ℕ) (q : Vector ℕ n) (i : Fin n) : Comparison :=
  let high := evaluate D (Function.update (read q) i D) F
  let low := evaluate D (Function.update (read q) i 0) F
  ⟨decide (high.value<low.value),high.reads+low.reads,high.products+low.products,high.additions+low.additions⟩

private theorem choose_eq (F : Formula n) (D : ℕ) (pos : 0<D) (q : Vector ℕ n) (i : Fin n)
    (bounds : ∀j,read q j≤D) : (compareChildren F D q i).one=ClauseProductMean.choose F (field D q) i := by
  have nz : (D:ℚ)≠0 := by exact_mod_cast pos.ne'
  have z := scaled_eq F D (Function.update (read q) i 0) pos (set_bound _ _ _ _ bounds (Nat.zero_le _))
  have o := scaled_eq F D (Function.update (read q) i D) pos (set_bound _ _ _ _ bounds le_rfl)
  simp only [bias_set,Nat.cast_zero,zero_div,div_self nz] at z o
  unfold ClauseProductMean.choose
  change decide (scaled F D (Function.update (read q) i D) < scaled F D (Function.update (read q) i 0))=_
  rw [field_read]
  apply decide_eq_decide.mpr
  calc
    _ ↔ ((scaled F D (Function.update (read q) i D):ℚ) < (scaled F D (Function.update (read q) i 0):ℚ)) :=
      by norm_cast
    _ ↔ _ := by rw [z,o,mul_lt_mul_left (pow_pos (by exact_mod_cast pos : (0:ℚ)<D) n)]

structure Result (n : ℕ) where
  numerators : Vector ℕ n
  calls : ℕ
  reads : ℕ
  products : ℕ
  additions : ℕ
  deriving Repr

def step (F : Formula n) (D : ℕ) (q : Vector ℕ n) (i : Fin n) : Result n :=
  if read q i=0 ∨ read q i=D then ⟨q,0,0,0,0⟩ else
    let compare := compareChildren F D q i
    ⟨q.set i.val (endpoint D compare.one),2,compare.reads,compare.products,compare.additions⟩

private theorem step_equiv (F : Formula n) (D : ℕ) (pos : 0<D) (q : Vector ℕ n) (i : Fin n)
    (bounds : ∀j,read q j≤D) : field D (step F D q i).numerators =
      (ClauseProductMean.step F (field D q) i).biases := by
  have nz : (D:ℚ)≠0 := by exact_mod_cast pos.ne'
  have guard : pinned (ClauseProductMean.read (field D q) i) ↔ read q i=0 ∨ read q i=D := by
    simp [pinned,field_read,bias,div_eq_one_iff_eq nz,nz,pos.ne']
  by_cases h : read q i=0 ∨ read q i=D
  · simp [step,h,ClauseProductMean.step,guard]
  · simp [step,h,ClauseProductMean.step,guard,field_set D pos,choose_eq F D pos q i bounds]

private theorem step_bounds (F : Formula n) (D : ℕ) (q : Vector ℕ n) (i : Fin n) (bounds : ∀j,read q j≤D) :
    ∀j,read (step F D q i).numerators j≤D := by
  unfold step
  split
  · exact bounds
  · simp only [read_set]
    apply set_bound _ _ _ _ bounds
    cases (compareChildren F D q i).one <;> simp [endpoint]

def round (F : Formula n) (D : ℕ) : List (Fin n) → Vector ℕ n → Result n
  | [],q => ⟨q,0,0,0,0⟩
  | i::is,q =>
    let first := step F D q i
    let tail := round F D is first.numerators
    ⟨tail.numerators,first.calls+tail.calls,first.reads+tail.reads,first.products+tail.products,
      first.additions+tail.additions⟩

private theorem round_equiv (F : Formula n) (D : ℕ) (pos : 0<D) (is : List (Fin n)) (q : Vector ℕ n)
    (bounds : ∀i,read q i≤D) : field D (round F D is q).numerators =
      (ClauseProductMean.run F is (field D q)).biases := by
  induction is generalizing q with
  | nil => rfl
  | cons i is ih =>
    simp only [round,ClauseProductMean.run]
    rw [ih _ (step_bounds F D q i bounds),step_equiv F D pos q i bounds]

private theorem round_calls (F : Formula n) (D : ℕ) (is : List (Fin n)) (q : Vector ℕ n) :
    (round F D is q).calls ≤ 2*is.length := by
  induction is generalizing q with
  | nil => simp [round]
  | cons i is ih =>
    have next := ih (step F D q i).numerators
    have first : (step F D q i).calls≤2 := by unfold step; split <;> norm_num
    simp only [round,List.length_cons,Nat.mul_succ]
    omega

def rounded (F : Formula n) (D : ℕ) (u : Fin n → ℕ) := round F D (List.finRange n) (Vector.ofFn u)

theorem call_bound (F : Formula n) (D : ℕ) (u : Fin n → ℕ) : (rounded F D u).calls ≤ 2*n := by
  simpa [rounded] using round_calls F D (List.finRange n) (Vector.ofFn u)

private def Metered (F : Formula n) (r : Result n) :=
  r.reads=r.calls*(n*ClauseViolationMoments.literalCount F) ∧
  r.products=r.calls*(n*F.length) ∧ r.additions=r.calls*F.length

private theorem step_meter (F : Formula n) (D : ℕ) (q : Vector ℕ n) (i : Fin n) :
    Metered F (step F D q i) := by
  obtain ⟨hr,hp,ha⟩ := cost F D (Function.update (read q) i D)
  obtain ⟨lr,lp,la⟩ := cost F D (Function.update (read q) i 0)
  by_cases fixed : read q i=0 ∨ read q i=D <;> simp [Metered,step,fixed,compareChildren,hr,hp,ha,lr,lp,la,two_mul]

private theorem round_meter (F : Formula n) (D : ℕ) (is : List (Fin n)) (q : Vector ℕ n) :
    Metered F (round F D is q) := by
  induction is generalizing q with
  | nil => simp [Metered,round]
  | cons i is ih =>
    obtain ⟨sr,sp,sa⟩ := step_meter F D q i
    obtain ⟨tr,tp,ta⟩ := ih (step F D q i).numerators
    simp [Metered,round,sr,sp,sa,tr,tp,ta,Nat.add_mul]

/-- Aggregate the counters returned by the actual integer endpoint comparisons. -/
theorem decode_cost (F : Formula n) (D : ℕ) (u : Fin n → ℕ) :
    (rounded F D u).reads ≤ 2*n*(n*ClauseViolationMoments.literalCount F) ∧
    (rounded F D u).products ≤ 2*n*(n*F.length) ∧ (rounded F D u).additions ≤ 2*n*F.length := by
  obtain ⟨r,p,a⟩ : Metered F (rounded F D u) := round_meter F D (List.finRange n) (Vector.ofFn u)
  rw [r,p,a]
  exact ⟨Nat.mul_le_mul_right _ (call_bound F D u),Nat.mul_le_mul_right _ (call_bound F D u),
    Nat.mul_le_mul_right _ (call_bound F D u)⟩

def witness (F : Formula n) (D : ℕ) (u : Fin n → ℕ) : Vector Bool n :=
  let result := (rounded F D u).numerators
  Vector.ofFn (fun i => decide (read result i=D))

def decode (F : Formula n) (D : ℕ) (u : Fin n → ℕ) : Fin n → Bool :=
  let answer := witness F D u
  fun i=>answer[i.val]

theorem decode_eq (F : Formula n) (D : ℕ) (u : Fin n → ℕ) (pos : 0<D) (bounds : ∀i,u i≤D) :
    decode F D u=ClauseProductMean.decode F (bias D u) := by
  have nz : (D:ℚ)≠0 := by exact_mod_cast pos.ne'
  have init : read (Vector.ofFn u)=u := by funext i; simp [read]
  have final : field D (rounded F D u).numerators = (ClauseProductMean.rounded F (bias D u)).biases := by
    simpa [rounded,ClauseProductMean.rounded,field,init] using
      round_equiv F D pos (List.finRange n) (Vector.ofFn u) (by rwa [init])
  funext i
  simp [decode,witness,ClauseProductMean.decode,ClauseProductMean.witness,←final,field_read,
    bias,div_eq_one_iff_eq nz]

theorem small_iff (F : Formula n) (D : ℕ) (u : Fin n → ℕ) (pos : 0<D) (bounds : ∀i,u i≤D) :
    scaled F D u<D^n ↔ ClauseProductMean.mean F (bias D u)<1 := by
  have positive : 0<(D:ℚ)^n := pow_pos (by exact_mod_cast pos) _
  calc
    _ ↔ (scaled F D u:ℚ)<(D:ℚ)^n := by norm_cast
    _ ↔ _ := by
      rw [scaled_eq F D u pos bounds]
      calc
        _ ↔ (D:ℚ)^n*ClauseProductMean.mean F (bias D u) < (D:ℚ)^n*1 := by rw [mul_one]
        _ ↔ _ := mul_lt_mul_left positive

theorem decode_model (F : Formula n) (D : ℕ) (u : Fin n → ℕ) (pos : 0<D) (bounds : ∀i,u i≤D)
    (small : scaled F D u<D^n) : F.eval (decode F D u)=true := by
  rw [decode_eq F D u pos bounds]
  have valid : ClauseProductMean.Bounds (bias D u) := by
    intro i
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · apply (div_le_one (by exact_mod_cast pos : (0:ℚ)<D)).mpr
      exact_mod_cast bounds i
  exact ClauseProductMean.decode_model F _ valid ((small_iff F D u pos bounds).mp small)

theorem decode_cut (F : Formula n) (D : ℕ) (u : Fin n → ℕ) (pos : 0<D) (bounds : ∀i,u i≤D)
    (small : scaled F D u<D^n) :
    IsingImprovement.weight F (EqualityChainCut.candidate F (decode F D u)) = -2 := by
  rw [EqualityChainCut.candidate_weight,(EqualityChainCut.zero_violations ..).mpr
    (decode_model F D u pos bounds small)]
  decide

end PhysicalPnp.ClauseProductMeanInteger
