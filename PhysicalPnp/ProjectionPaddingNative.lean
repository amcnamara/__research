import PhysicalPnp.ProjectionPadding
import PhysicalPnp.HistoryWriterLoader
import PhysicalPnp.FixedSearchClockedDescription

/-! A uniform native writer for each fixed exponent. A read-only input track
supplies the copy loop. The finite control does not contain an input-sized program. -/
namespace PhysicalPnp.ProjectionPadding

open HistoryWriter HistoryWriter.Nested HistoryWriter.Stream HistoryWriter.RecordCode
open private repeat_blank from PhysicalPnp.HistoryWriterRecordCode
open private power_bound from PhysicalPnp.FixedSearchClockedDescription

private inductive Reg | cursor | digits | size deriving DecidableEq, Fintype

private def copyBit : Script Reg :=
  .on .cursor (fun m _=>m == Mark.bit true) (.bit true) (.bit false)

private def script : Script Reg := batch
  [text [true,true,true],.loop .cursor .digits (text [true,false]),
   text [false,true,false,false,false],.loop .cursor .size copyBit]

private def values (k n : ℕ) : Reg→ℕ | .cursor=>0 | .digits=>k | .size=>n

private theorem copy_eq (x : Word) (a : Reg→ℕ) (n : ℕ) (size : a .size=n) (actual : n=x.length) :
    (Script.loop .cursor .size copyBit).value x a=x := by
  subst n
  rw [Script.value,actual,fold_ofFn]
  have h (i : Fin x.length) : copyBit.value x (Function.update a .cursor (0+i.val))=[x[i.val]] := by
    simp only [copyBit,Script.value,testAt,Nat.zero_add,Function.update_self,Loader.layout_at x i]
    cases x[i.val] <;> rfl
  simp only [h]
  have flat (w : Word) : (w.map (fun b=>[b])).flatten=w := by induction w <;> simp_all
  simpa only [flat] using congrArg List.flatten (show
      List.ofFn (fun i : Fin x.length=>[x[i.val]])=x.map (fun b=>[b]) by
    apply List.ext_getElem <;> simp)

private theorem value_eq (x : Word) (k : ℕ) :
    script.value x (values k x.length)=prepend k x := by
  have cp:=copy_eq x (values k x.length) x.length rfl rfl
  simp only [script,value_batch,List.flatMap_cons,List.flatMap_nil,value_text,cp,
    List.append_nil,Script.value,values,repeat_blank]
  simp [prepend,header,List.append_assoc]
  exact cp

private noncomputable def poly (d : ℕ) : Polynomial ℕ := (Polynomial.X+2)^d

private theorem poly_eval (n d : ℕ) : (poly d).eval n=(n+2)^d := by simp [poly]

private noncomputable def settings (d : ℕ) : Bounds.Settings Reg :=
  [(.digits,poly d),(.size,Polynomial.X)]

private theorem installed (d n : ℕ) :
    Bounds.install (settings d) n (zero Reg)=⟨values ((n+2)^d) n,[]⟩ := by
  have eq (u v : Bank Reg) (hr : u.reg=v.reg) (ho : u.out=v.out) : u=v := by cases u; cases v; congr
  apply eq
  · funext r
    cases r <;> simp [Bounds.install,settings,Stream.set,zero,values,Function.update_apply,poly_eval]
  · rfl

/-- An ordinary single-head transducer emits the padded CNF bytes, returns to the
origin, and uses a polynomial clock on every input, including malformed inputs. -/
theorem writes (d : ℕ) : MachineReduction.Writes (record d) := by
  let upper:=poly d+Polynomial.X
  apply Bounds.writes (settings d) script.code script.start _ (script.cost.comp upper)
  intro x
  let k:=(x.length+2)^d
  have safe : script.Safe := by
    simp [script,copyBit,Script.Safe,Script.changes]
  have bound (r : Reg) : values k x.length r≤upper.eval x.length := by
    cases r <;> simp [upper,values,poly_eval,k]
  have fresh (r : Reg) (changed : script.changes r) : values k x.length r=0 := by
    cases r <;> simp_all [script,copyBit,Script.changes,values]
  obtain ⟨t,ht,ran⟩:=executes script safe x _ (upper.eval x.length) bound fresh []
  rw [installed]
  exact ⟨t,by simpa [Polynomial.eval_comp] using ht,_,ran,by simp [value_eq,record,k]⟩

/-- Any ordinarily materialized file has length bounded by a single power of
the input length plus two. The head must visit its new output delimiter. -/
theorem writes_length {f : Word→Word} (writer : MachineReduction.Writes f) :
    ∃K : ℕ,∀x,(f x).length≤(x.length+2)^K := by
  obtain ⟨E,out,p,blank,writesAll⟩:=writer
  obtain ⟨K,cap⟩:=power_bound (Polynomial.X+p)
  refine ⟨K,fun x=>?_⟩
  obtain ⟨t,ht,_,_,finished⟩:=writesAll x
  have bound:=cap x.length
  simp only [Polynomial.eval_add,Polynomial.eval_X] at bound
  have used:=MachineReduction.output_length E out blank _ _ t finished
  omega

/-- A schedule that ever exceeds each fixed exponent cannot be an ordinary
polynomial-time writer of these records, even on an arbitrarily sparse set
of input lengths. -/
theorem schedule_bounded (degree : ℕ→ℕ)
    (writer : MachineReduction.Writes (fun x=>record (degree x.length) x)) :
    ∃K : ℕ,∀n,degree n≤K := by
  obtain ⟨K,cap⟩:=writes_length writer
  refine ⟨K,fun n=>?_⟩
  let y:=List.replicate n false
  have size : y.length=n := List.length_replicate
  have low:=private_width (degree y.length) y
  have high:=cap y
  rw [←size]
  exact (pow_le_pow_iff_right₀ (by omega : 1<y.length+2)).mp (low.trans high)

/-- Choosing the degree as the current input length still preserves SAT but
cannot be materialized by an ordinary polynomial-clock head. -/
theorem no_diagonal_writer : ¬MachineReduction.Writes (fun x=>record x.length x) := by
  intro writer
  obtain ⟨K,cap⟩:=schedule_bounded id writer
  have h : K+1≤K:=cap (K+1)
  omega

end PhysicalPnp.ProjectionPadding
