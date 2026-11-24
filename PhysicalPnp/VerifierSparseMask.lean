import PhysicalPnp.VerifierSparseMaskSearch
import PhysicalPnp.FixedSearchNativeOutput
import PhysicalPnp.ConeLoaderComparison

/-! One fixed ordinary single-head writer searches all raw SAT files. Its
transition count is polynomial when the number of public sign slots is at
most any fixed multiple of the bit length of the raw file length. -/
namespace PhysicalPnp.VerifierSparseMask

open OracleCertificateEnumeration (Reg bit row)
open MachineReduction (Fresh)

private noncomputable abbrev source:=OracleCertificateEnumeration.Parallel.code Reg.raw (graph BinarySATMembership.verifier)
private noncomputable def start : OracleCertificateEnumeration.Parallel.Mode Reg (Symbol BinarySATMembership.verifier.workSymbols)
    (Phase BinarySATMembership.verifier.extraStates BinarySATMembership.verifier.workSymbols) Bool :=
  .scan .reverse Finset.univ (fun _=>none)

noncomputable def writer : Machine := OracleCertificateEnumeration.Stack.machine source start Reg.raw bit
noncomputable def output : Symbol writer.workSymbols→Mark :=
  FixedSearchNative.display source start Reg.raw bit Reg.unary readMark

def word (x : Word) := (result x).getD []

noncomputable def stackTicks (n c : ℕ) := 21*(2*n+2+c*roundCost.eval n)
noncomputable def headTicks (n c : ℕ) := 1+stackTicks n c*(2*(n+stackTicks n c)+3)

/-- Both answers halt on the original raw tape. On YES the fresh output is an
accepted full mask. On NO it is empty. The uniform clock counts every native
head movement, including reads, writes, and the return to the origin. -/
theorem native (x : Word) :
    ∃t≤headTicks x.length (2^(count x)),
      (writer.run (writer.initial x []) t).control=.halt (HistoryCNF.binarySATLanguage x) ∧
      Fresh writer output (word x) (writer.run (writer.initial x []) t) := by
  obtain ⟨endBank,⟨k,cap,path⟩,printed⟩:=controller x
  have serial:=OracleCertificateEnumeration.Parallel.transfer Reg.raw _ path
  have init : OracleCertificateEnumeration.Stack.load Reg.raw (bit (a:=BinarySATMembership.verifier.workSymbols)) x=
      bank x.reverse [] [] [] [] [] := by
    funext i; cases i <;> simp [OracleCertificateEnumeration.Stack.load,bank,row,Function.update_apply]
  rw [←init] at serial
  have regCount : 3*(Fintype.card Reg+1)=21 := by decide
  obtain ⟨t,budget,stop,fresh⟩:=FixedSearchNative.compiled_output source start Reg.raw bit x _ _ _ _ serial
    Reg.unary readMark printed
  refine ⟨t,budget.trans ?_,?_,fresh⟩
  · simp only [headTicks,stackTicks,regCount]
    have steps : k*21≤21*(2*x.length+2+2^(count x)*roundCost.eval x.length) := by omega
    gcongr
  · rwa [result_sat] at stop

theorem accepted_output (x : Word) (yes : HistoryCNF.binarySATLanguage x=true) :
    BinarySATVerifier.accepts x (word x)=true ∧ (word x).length=x.length := by
  have present:=(result_sat x).trans yes
  cases h:result x with
  | none=>rw [h] at present; contradiction
  | some w=>
    have hit:=first_sound _ _ _ _ w h
    exact ⟨by simpa [word,h] using hit,by simpa [word,h] using ((BinarySATMembership.accepts_iff _ _).mp hit).1⟩

theorem rejected_output (x : Word) (no : HistoryCNF.binarySATLanguage x=false) : word x=[] := by
  have empty:=(result_sat x).trans no
  cases h:result x with
  | none=>simp [word,h]
  | some w=>rw [h] at empty; contradiction

/-- k is fixed in the input-length clock. It is absent from the searcher's
transition table. -/
noncomputable def clock (k : ℕ) : Polynomial ℕ :=
  let n:=Polynomial.X
  let steps:=21*(2*n+2+(2*(n+1))^k*roundCost)
  1+steps*(2*(n+steps)+3)

private theorem clock_eval (k n : ℕ) : (clock k).eval n=headTicks n ((2*(n+1))^k) := by
  simp [clock,headTicks,stackTicks]

theorem slot_budget (k n h : ℕ) (small : h≤k*(n+1).size) : 2^h≤(2*(n+1))^k := by
  have pos:=Nat.size_pos.mpr (show 0<n+1 by omega)
  have lower : 2^((n+1).size-1)≤n+1:=Nat.lt_size.mp (by omega)
  have bound : 2^(n+1).size≤2*(n+1) := calc
    2^(n+1).size = 2^((n+1).size-1+1) := by congr 1; omega
    _ = 2^((n+1).size-1)*2 := pow_succ ..
    _ ≤ 2*(n+1) := by omega
  calc 2^h ≤ 2^(k*(n+1).size) := Nat.pow_le_pow_right (by decide) small
       _ = (2^(n+1).size)^k := by rw [←pow_mul,Nat.mul_comm]
       _ ≤ _ := Nat.pow_le_pow_left bound k

theorem promised_writer (k : ℕ) (x : Word) (small : count x≤k*(x.length+1).size) :
    ∃t≤(clock k).eval x.length,
      (writer.run (writer.initial x []) t).control=.halt (HistoryCNF.binarySATLanguage x) ∧
      Fresh writer output (word x) (writer.run (writer.initial x []) t) := by
  obtain ⟨t,time,stop,printed⟩:=native x
  refine ⟨t,time.trans ?_,stop,printed⟩
  rw [clock_eval]
  have countBound:=slot_budget _ _ _ small
  unfold headTicks stackTicks
  gcongr

theorem promised_decision (k : ℕ) (x : Word) (small : count x≤k*(x.length+1).size) :
    (writer.run (writer.initial x []) ((clock k).eval x.length)).control=.halt (HistoryCNF.binarySATLanguage x) := by
  obtain ⟨t,within,stop,_⟩:=promised_writer k x small
  exact writer.halt_persists _ within stop

/-- A total ordinary P language that can only accept actual SAT files and
agrees with SAT on the entire sign-slot promise. The fixed polynomial timer
can cut off the search on other files. -/
noncomputable def limited (k : ℕ) : Language :=
  fun x=>writer.device.output x ((clock k+clock k+1).eval x.length)

theorem limited_inP (k : ℕ) : InP (limited k) := local_device_inP ..

theorem limited_correct (k : ℕ) (x : Word) (small : count x≤k*(x.length+1).size) :
    limited k x=HistoryCNF.binarySATLanguage x := by
  simp only [limited,LocalDevice.output,Machine.device_start,Polynomial.eval_add,Polynomial.eval_one]
  exact writer.origin_output x [] _ _ (promised_decision k x small)

theorem limited_sound (k : ℕ) (x : Word) (hit : limited k x=true) : HistoryCNF.binarySATLanguage x=true := by
  by_contra! no
  obtain ⟨t,_,stop,_⟩:=native x
  rw [Bool.eq_false_iff.mpr no] at stop
  have dark:=writer.reject_stays_dark _ stop ((clock k+clock k+1).eval x.length) 0
  simp only [limited,LocalDevice.output,Machine.device_start] at hit
  exact Bool.noConfusion (dark.symm.trans hit)

end PhysicalPnp.VerifierSparseMask
