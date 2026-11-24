import PhysicalPnp.FixedSearchNativeRounds
import PhysicalPnp.FixedSearchNativeOutput

/-! The ordinary single-head transducer that writes a complete SAT witness
mask from one fixed prefix decider. The native transition table depends on
that decider alone. All file lengths use the same finite control. -/
namespace PhysicalPnp.FixedSearchNative

open OracleCertificateEnumeration (Reg bit delim)

private noncomputable abbrev source (D : Machine) :=
  OracleCertificateEnumeration.Parallel.code Reg.raw (graph D)

private def start (D : Machine) : OracleCertificateEnumeration.Parallel.Mode Reg (Symbol D.workSymbols)
    (Mode D.extraStates D.workSymbols) Bool := .scan .load Finset.univ (fun _=>none)

noncomputable def writer (D : Machine) : Machine :=
  OracleCertificateEnumeration.Stack.machine (source D) (start D) Reg.raw bit

def mark : Symbol a → Mark := Sum.elim id (fun _=>.blank)

noncomputable def output (D : Machine) : Symbol (writer D).workSymbols → Mark :=
  display (source D) (start D) Reg.raw bit Reg.count mark

noncomputable def sourceClock (p : Polynomial ℕ) : Polynomial ℕ := instructions p * 21

noncomputable def clock (p : Polynomial ℕ) : Polynomial ℕ :=
  1+sourceClock p*(2*(Polynomial.X+sourceClock p)+3)

/-- One simultaneous six-register instruction compiles to 21 serial stack actions. -/
theorem register_count : 3*(Fintype.card Reg+1)=21 := by decide

/-- The polynomial bounds the actual native head moves through the fresh,
delimited output. The bound also charges copying and erasing every query. -/
theorem native (D : Machine) (p : Polynomial ℕ) (ask : Word→Bool) (x : Word)
    (checked : Answers D ask x (p.eval x.length)) :
    ∃t≤(clock p).eval x.length,
      ((writer D).run ((writer D).initial x []) t).control=.halt true ∧
      MachineReduction.Fresh (writer D) (output D) (extend ask x [] x.length) ((writer D).run ((writer D).initial x []) t) := by
  obtain ⟨k,small,path⟩ := controller D p ask x checked
  have serial := OracleCertificateEnumeration.Parallel.transfer Reg.raw _ path
  have data : ((outputBank (a:=D.workSymbols) x (extend ask x [] x.length) Reg.count).reverse.map mark) =
      (extend ask x [] x.length).map Mark.bit ++ [.delimiter] := by
    simp [outputBank,mark,bit,delim,List.map_map,Function.comp_def]
  obtain ⟨t,within,halt,fresh⟩ := compiled_output (source D) (start D) Reg.raw bit x _ _ true _ serial Reg.count mark data
  refine ⟨t,within.trans ?_,halt,fresh⟩
  simp only [clock,sourceClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_X,
    Polynomial.eval_ofNat,register_count]
  gcongr

/-- Any single ordinary prefix decider with a uniform polynomial clock gives
one single-head writer on the unmodified binary SAT input layout. -/
theorem writes (D : Machine) (p : Polynomial ℕ) (ask : Word→Bool)
    (checked : ∀x,Answers D ask x (p.eval x.length)) :
    MachineReduction.Writes (fun x=>extend ask x [] x.length) := by
  refine ⟨writer D,output D,clock p,display_blank ..,?_⟩
  intro x
  obtain ⟨t,small,halt,fresh⟩ := native D p ask x (checked x)
  exact ⟨t,small,true,halt,fresh⟩

/-- If ordinary P equals NP, the canonical full mask is in native polynomial
tape-output time, with no answer oracle or input-dependent transition table. -/
theorem writes_of_equal (equal : PEqualsNP) : MachineReduction.Writes mask := by
  obtain ⟨D,p,checked⟩ := FixedSearchPrefix.uniform_queries equal
  exact writes D p _ checked

end PhysicalPnp.FixedSearchNative
