import PhysicalPnp.OracleCertificateEnumerationSim
import PhysicalPnp.OracleCertificateEnumerationReject

/-! Exhaustive search over the n valid binary indices has an ordinary
polynomial single-head clock whenever the supplied ordinary checker
has a polynomial clock on its valid paired inputs. -/
namespace PhysicalPnp.OracleCertificateEnumeration

open Parallel OraclePhysical

def anyThrough (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0 | j+1 => f (j+1) || anyThrough f j

theorem anyThrough_iff (f : ℕ → Bool) (j : ℕ) : anyThrough f j = true ↔ ∃i≤j, f i=true := by
  induction j with
  | zero => simp [anyThrough]
  | succ j ih =>
    rw [anyThrough,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨i,le,hit⟩)
      · exact ⟨j+1,le_rfl,h⟩
      · exact ⟨i,le.trans (Nat.le_succ _),hit⟩
    · rintro ⟨i,hi,hit⟩
      by_cases last : i=j+1
      · exact Or.inl (last ▸ hit)
      · exact Or.inr ⟨i,by omega,hit⟩

def atLength (test : ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false | m+1 => anyThrough (test (m+1)) m

def tally (test : ℕ → ℕ → Bool) (x : Word) : Bool :=
  if x=unary x.length then atLength test x.length else false

/-- Only well-formed certificates representing indices below n are
ever submitted. The checker can behave arbitrarily on every other tape. -/
def CheckAt (D : Machine) (p : Polynomial ℕ) (test : ℕ→ℕ→Bool) (n : ℕ) :=
  ∀ s, s.length=Nat.clog 2 n → value s<n →
    (D.run (D.initial (unary n) s) (p.eval n)).control = .halt (test n (value s))

def Checks (D : Machine) (p : Polynomial ℕ) (test : ℕ→ℕ→Bool) := ∀n, CheckAt D p test n

def roundBudget (n t : ℕ) := 20*(n+t+2)

private theorem trials (D : Machine) (p : Polynomial ℕ) (test : ℕ→ℕ→Bool) (n : ℕ) (check : CheckAt D p test n)
    (j : ℕ) (s : Word) (rep : value s=j) (valid : j<n) (width : s.length=Nat.clog 2 n)
    (small : s.length≤n) :
    ∃out,Runs D (.inl .prep) (bank [] n s [] [] []) ((j+1)*roundBudget n (p.eval n))
      (.inr (anyThrough (test n) j)) out := by
  let t := p.eval n
  obtain ⟨l,r,height,run⟩ := checker_call D n s t (test n j)
    (by rw [←rep]; exact check s width (rep ▸ valid))
  have first := (prepare D n s).join run
  cases hit : test n j with
  | true =>
    have yes : anyThrough (test n) j=true := (anyThrough_iff ..).mpr ⟨j,le_rfl,hit⟩
    rw [hit] at first
    rw [yes]
    refine ⟨_,first.mono ?_⟩
    change _ ≤ (j+1)*roundBudget n t
    have base : 2*(s.length+n)+4+2*t ≤ roundBudget n t := by unfold roundBudget; omega
    exact base.trans (Nat.le_mul_of_pos_left _ (by omega))
  | false =>
    rw [hit] at first
    have prefixRun := first.join (clean D n s l r)
    have sub := borrow D [] n s []
    have oneRound : ((2*(s.length+n)+4+2*t)+(l.length+r.length+1))+(2*s.length+List.length ([] : Word)+2)
        ≤ roundBudget n t := by unfold roundBudget; simp only [List.length_nil]; omega
    cases nextWord : decrement s with
    | none =>
      have spec := decrement_spec s
      rw [nextWord] at sub spec
      have zero : j=0 := rep.symm.trans spec
      subst j
      change test n (value s)=false at hit
      have no : anyThrough (test n) (value s)=false := by simpa [spec,anyThrough] using hit
      rw [no,spec,Nat.zero_add,Nat.one_mul]
      exact ⟨_,(prefixRun.join sub).mono oneRound⟩
    | some y =>
      have spec := decrement_spec s
      rw [nextWord] at sub spec
      obtain ⟨len,down⟩ := spec
      have eq : j=value y+1 := rep.symm.trans down
      have previous : value y<j := by omega
      obtain ⟨out,remaining⟩ := trials D p test n check (value y) y rfl (by omega)
        (len.trans width) (len.le.trans small)
      have answer : anyThrough (test n) j=anyThrough (test n) (value y) := by
        rw [eq,anyThrough,←eq,hit]; rfl
      rw [answer]
      have combined := ((prefixRun.join sub).mono (by exact oneRound)).join remaining
      exact ⟨out,combined.mono (by change roundBudget n t+(value y+1)*roundBudget n t ≤ (j+1)*roundBudget n t
                                   rw [←eq,Nat.add_mul,one_mul,Nat.add_comm])⟩
termination_by j

noncomputable def instructions (p : Polynomial ℕ) : Polynomial ℕ :=
  64*(Polynomial.X+1)*(Polynomial.X+p+2)

private theorem unary_path (D : Machine) (p : Polynomial ℕ) (test : ℕ→ℕ→Bool) (m : ℕ)
    (check : CheckAt D p test (m+1)) :
    ∃out,Runs D (.inl .first) (Stack.load Reg.raw bit (unary (m+1))) ((instructions p).eval (m+1))
      (.inr (anyThrough (test (m+1)) m)) out := by
  obtain ⟨b,search⟩ := trials D p test (m+1) check m (digits m) (digits_value _) (by omega)
    (digits_length _) ((width_le m).trans (Nat.le_succ _))
  refine ⟨b,((enter D m).join search).mono ?_⟩
  simp [instructions,roundBudget]
  nlinarith only [Nat.zero_le m,Nat.zero_le (p.eval (m+1)),Nat.zero_le (m*(p.eval (m+1))),Nat.zero_le (m*m)]

private theorem search_path (D : Machine) (p : Polynomial ℕ) (test : ℕ→ℕ→Bool) (check : Checks D p test) (x : Word) :
    ∃out,Runs D (.inl .first) (Stack.load Reg.raw bit x) ((instructions p).eval x.length)
      (.inr (tally test x)) out := by
  let n:=x.length
  have budget : (instructions p).eval n=64*(n+1)*(n+p.eval n+2) := by simp [instructions]
  by_cases unaryInput : x=unary n
  · have f : tally test x=atLength test n := if_pos unaryInput
    rw [f]
    change ∃out,Runs D _ (Stack.load Reg.raw bit x) ((instructions p).eval n) _ out
    rw [unaryInput]
    cases e : n with
    | succ m => exact unary_path D p test m (check _)
    | zero =>
      have ini : Stack.load Reg.raw (bit (a:=D.workSymbols)) [] = bank [] 0 [] [] [] [] := by
        funext r; cases r <;> simp [Stack.load,bank,row]
      have one : Runs D (.inl .first) (bank [] 0 [] [] [] []) 1 (.inr false) (bank [] 0 [] [] [] []) := by stack_tick
      change ∃out,Runs D _ (Stack.load Reg.raw bit []) _ (.inr false) out
      rw [ini]
      exact ⟨_,one.mono (by simp [instructions]; omega)⟩
  · obtain ⟨out,run⟩ := reject D x unaryInput
    rw [tally,if_neg unaryInput]
    refine ⟨out,run.mono ?_⟩
    change n*(2*n+3)+2 ≤ (instructions p).eval n
    rw [budget]
    nlinarith only [Nat.zero_le n,Nat.zero_le (p.eval n),Nat.zero_le (n*(p.eval n)),Nat.zero_le (n*n)]

noncomputable def sourceClock (p : Polynomial ℕ) : Polynomial ℕ :=
  instructions p * Polynomial.C (3*(Fintype.card Reg+1))
noncomputable def clock (p : Polynomial ℕ) : Polynomial ℕ :=
  1+sourceClock p*(2*(Polynomial.X+sourceClock p)+3)

noncomputable def searchMachine (D : Machine) : Machine :=
  Stack.machine (Parallel.code Reg.raw (graph D))
    (Parallel.Mode.scan (Z:=Bool) Mode.first Finset.univ (fun _ => none)) Reg.raw bit

private theorem realize (D : Machine) (p : Polynomial ℕ) (x : Word) (v : Bool)
    (finishes : ∃out,Runs D (.inl .first) (Stack.load Reg.raw bit x) ((instructions p).eval x.length)
      (.inr v) out) :
    let M:=searchMachine D
    (M.run (M.initial x []) ((clock p).eval x.length)).control=.halt v := by
  obtain ⟨b,t,small,path⟩ := finishes
  have tape := Stack.compiled_path (Parallel.code Reg.raw (graph D))
    (Parallel.Mode.scan (Z:=Bool) Mode.first Finset.univ (fun _ => none)) Reg.raw bit x _ v b
    (Parallel.transfer Reg.raw _ path)
  obtain ⟨u,within,halt⟩ := tape
  apply (searchMachine D).halt_persists _ _ halt
  apply within.trans
  simp only [clock,sourceClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat]
  gcongr

/-- The single searching machine also works length by length when the
checker has its promised behavior only at that particular length. -/
theorem unary_checked (D : Machine) (p : Polynomial ℕ) (test : ℕ→ℕ→Bool) (m : ℕ)
    (check : CheckAt D p test (m+1)) :
    let M:=searchMachine D
    (M.run (M.initial (unary (m+1)) []) ((clock p).eval (m+1))).control=.halt (anyThrough (test (m+1)) m) := by
  have run := unary_path D p test m check
  have len : (unary (m+1)).length=m+1 := by simp [unary]
  simpa only [len] using realize D p (unary (m+1)) _ (by simpa only [len] using run)

/-- Uniform closure in the ordinary single-head model. The searching
machine has a single fixed transition table at all lengths. -/
theorem enumerate (D : Machine) (p : Polynomial ℕ) (test : ℕ→ℕ→Bool) (check : Checks D p test) :
    InP (tally test) :=
  ⟨searchMachine D,clock p,fun x => realize D p x _ (search_path D p test check x)⟩

end PhysicalPnp.OracleCertificateEnumeration
