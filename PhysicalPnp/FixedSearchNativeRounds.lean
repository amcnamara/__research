import PhysicalPnp.FixedSearchNativeCall
import PhysicalPnp.FixedSearchPrefix

/-! Recover a complete raw mask with one fresh prefix query per input bit. The
branch rule is valid on malformed and unsatisfiable files as well as SAT files. -/
namespace PhysicalPnp.FixedSearchNative

open OracleCertificateEnumeration (bank bit delim row Reg)
open OracleCertificateEnumeration.Parallel
open FixedSearchPrefix (encode language)

def choice (ask : Word → Bool) (x p : Word) := !(ask (encode x (p++[false])))

def extend (ask : Word → Bool) (x p : Word) : ℕ → Word
  | 0 => p
  | k+1 => extend ask x (p++[choice ask x p]) k

def mask (x : Word) : Word := extend language x [] x.length

theorem extend_length (ask : Word → Bool) (x p : Word) (k : ℕ) :
    (extend ask x p k).length=p.length+k := by
  induction k generalizing p with
  | zero => simp [extend]
  | succ k ih => simp [extend,ih]; omega

@[simp] theorem mask_length (x : Word) : (mask x).length=x.length := by simp [mask,extend_length]

private theorem choice_value (x p : Word) (short : p.length<x.length) :
    language (encode x (p++[choice language x p]))=language (encode x p) := by
  rw [FixedSearchPrefix.branch x p short]
  cases h : language (encode x (p++[false])) <;> simp [choice,h]

private theorem extend_value (x p : Word) (k : ℕ) (valid : p.length+k≤x.length) :
    language (encode x (extend language x p k))=language (encode x p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [extend,ih (p++[choice language x p]) (by simp; omega)]
    exact choice_value x p (by omega)

/-- The public binary verifier accepts the returned mask exactly on satisfiable files. -/
theorem mask_checked (x : Word) : BinarySATVerifier.accepts x (mask x) = HistoryCNF.binarySATLanguage x := by
  rw [←FixedSearchPrefix.full_prefix x (mask x) (mask_length x),mask,
    extend_value x [] x.length (by simp),FixedSearchPrefix.empty_prefix]

/-- The output register now contains its explicit boundary mark. -/
def outputBank (x y : Word) : OracleCertificateEnumeration.Stack.Bank Reg (Symbol a) :=
  row (x.reverse.map bit) [] (delim::y.reverse.map bit) [] [] []

def perRound (n t : ℕ) := 8*n+4*t+16

def Answers (D : Machine) (ask : Word → Bool) (x : Word) (t : ℕ) :=
  ∀p : Word, p.length≤x.length → (D.run (D.initial (encode x p) []) t).control=.halt (ask (encode x p))

/-- The controller always writes a full word. No assumption about the
content or truthfulness of the fixed prefix decider enters the runtime bound. -/
theorem rounds (D : Machine) (ask : Word → Bool) (x p : Word) (k t : ℕ)
    (checks : Answers D ask x t) (valid : p.length+k≤x.length) :
    Runs D (.inl .choose) (bank x.reverse k p.reverse [] [] []) (k*perRound x.length t+1)
      (.inr true) (outputBank x (extend ask x p k)) := by
  induction k generalizing p with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,extend]
    dsimp [outputBank]
    prefix_tick
  | succ k ih =>
    let u := encode x (p++[false])
    have fit : (p++[false]).length≤x.length := by simp; omega
    obtain ⟨l,r,size,dec⟩ := call D x.reverse k p.reverse u t (ask u) (checks _ fit)
    have first := ((prepare D x p k).join dec).join (finish D x.reverse k p.reverse (ask u) l r)
    have bound : u.length = 2*(p.length+1)+1+x.length := by simp [u,FixedSearchPrefix.encode_length]
    have step := first.mono (u:=perRound x.length t) (by unfold perRound; omega)
    have bits : (p++[choice ask x p]).reverse=(!(ask u))::p.reverse := by simp [choice,u]
    have rest := ih (p++[choice ask x p]) (by simp; omega)
    rw [bits] at rest
    exact (step.join rest).mono (by rw [Nat.add_mul,Nat.one_mul]; omega)

noncomputable def instructions (p : Polynomial ℕ) : Polynomial ℕ :=
  2*Polynomial.X+2+Polynomial.X*(8*Polynomial.X+4*p+16)+1

theorem controller (D : Machine) (p : Polynomial ℕ) (ask : Word → Bool) (x : Word)
    (checks : Answers D ask x (p.eval x.length)) :
    Runs D (.inl .load) (OracleCertificateEnumeration.Stack.load Reg.raw bit x) ((instructions p).eval x.length)
      (.inr true) (outputBank x (extend ask x [] x.length)) := by
  have one := enter D x
  have search := rounds D ask x [] x.length _ checks (by simp)
  apply (one.join search).mono
  simp [instructions,perRound]
  omega

end PhysicalPnp.FixedSearchNative
