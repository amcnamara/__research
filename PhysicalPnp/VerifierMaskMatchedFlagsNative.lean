import PhysicalPnp.VerifierMaskMatchedFlags
import PhysicalPnp.FiniteObservation
import PhysicalPnp.VerifierMaskHornRecoveryParityNative

/-! A single read-only pass through the literal signs, with no information
about the lengths of the names, the number of clauses or the padding. The
same twelve numerical controls read every promised input. -/
namespace PhysicalPnp.VerifierMaskMatchedFlagsNative
open BinarySATRaw (code digitsCode clauseCode)
open VerifierMaskSlots (Phase next)
open private phaseIds from PhysicalPnp.VerifierMaskHornRecoveryParityNative
open private scanMachine scan_prefix scan_result from PhysicalPnp.FiniteObservation

private def step (s : Phase×Bool) (b : Bool) : Phase×Bool :=
  (next s.1 b,if s.1=.sign then s.2 ^^ b else s.2)

def read (x : Word) := !(x.foldl step (.top,false)).2

private theorem digits (ds : Word) (a : Bool) :
    (digitsCode ds).foldl step (.tag,a)=(.clause,a) := by
  induction ds with
  | nil=>rfl
  | cons b ds ih=>exact ih

private theorem clause (c : List BinarySATRaw.Literal) (a : Bool) :
    (clauseCode c).foldl step (.clause,a)=(.top,(c.map Prod.snd).foldl Bool.xor a) := by
  induction c generalizing a with
  | nil=>rfl
  | cons l c ih=>
    change ((l.2 :: digitsCode l.1) ++ clauseCode c).foldl step (.sign,a)=_
    rw [List.foldl_append]
    change (clauseCode c).foldl step ((digitsCode l.1).foldl step (.tag,a ^^ l.2))=_
    rw [digits,ih]
    rfl

private theorem formula (R : BinarySATRaw.Formula) (a : Bool) :
    (code R).foldl step (.top,a)=(.stop,(R.flatMap (List.map Prod.snd)).foldl Bool.xor a) := by
  induction R generalizing a with
  | nil=>rfl
  | cons c R ih=>
    change (clauseCode c ++ code R).foldl step (.clause,a)=_
    rw [List.foldl_append,clause,ih,List.flatMap_cons,List.foldl_append]

theorem read_code (R : BinarySATRaw.Formula) :
    read (code R)= !((R.flatMap (List.map Prod.snd)).foldl Bool.xor false) := by simp [read,formula]

private theorem copies (m : ℕ) :
    ((List.replicate m VerifierMaskHornRepeat.row).flatMap (List.map Prod.snd)).foldl Bool.xor false=false := by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [List.replicate_succ,List.flatMap_cons,List.foldl_append]; exact ih

/-- The fixed padding packet adds two true signs and two false signs. -/
theorem pad_read (R : BinarySATRaw.Formula) : read (VerifierMaskHornRepeat.pad (code R))=read (code R) := by
  rw [VerifierMaskHornRepeat.pad_code,read_code,read_code,List.flatMap_append,List.foldl_append,copies]

theorem two_units (ds es : Word) (b : Bool) : read (code [[(ds,true)],[(es,b)]])=b := by
  rw [read_code]
  cases b <;> rfl

private def index : (Phase×Bool) ≃ Fin 12 := (phaseIds.prodCongr finTwoEquiv.symm).trans finProdFinEquiv
private def advance (i : Fin 12) (b : Bool) := index (step (index.symm i) b)
private def finish (i : Fin 12) := !(index.symm i).2

def machine := scanMachine (q:=11) advance finish

theorem controls : machine.extraStates+1=12 ∧ machine.workSymbols=0 := ⟨rfl,rfl⟩

private theorem simulate (x : Word) (i : Fin 12) : index.symm (x.foldl advance i)=x.foldl step (index.symm i) := by
  induction x generalizing i with
  | nil=>rfl
  | cons b x ih=>simp [List.foldl,advance,ih]

theorem halts (x : Word) :
    (machine.run (machine.initial x []) (x.length+1)).control=.halt (read x) := by
  have eq:=congrArg (fun q : Phase×Bool=> !q.2) (simulate x 0)
  exact (scan_result (q:=11) advance finish x).trans (congrArg Control.halt eq)

theorem scanning (x : Word) (t : ℕ) (early : t≤x.length) :
    let z:=machine.run (machine.initial x []) t
    (∃q,z.control=.live q) ∧ z.pos=(t:ℤ) ∧ z.tape=(machine.initial x []).tape := by
  have eq:=scan_prefix (q:=11) advance finish x t early
  change machine.run (machine.initial x []) t=_ at eq
  dsimp only
  rw [eq]
  exact ⟨⟨_,rfl⟩,rfl,rfl⟩

theorem native_units (ds es : Word) (b : Bool) :
    let y:=VerifierMaskHornRepeat.pad (code [[(ds,true)],[(es,b)]])
    (machine.run (machine.initial y []) (y.length+1)).control=.halt b :=
  (halts _).trans (congrArg Control.halt ((pad_read _).trans (two_units ds es b)))

theorem raw_read (n : ℕ) (b : Bool) : read (VerifierMaskMatchedFlags.raw n b)=b :=
  two_units _ _ _

/-- The same numerical machine handles either valid flag without n as input. -/
theorem native (n : ℕ) (b : Bool) :
    let y:=VerifierMaskMatchedFlags.file n b
    (machine.run (machine.initial y []) (y.length+1)).control=.halt b :=
  native_units _ _ _

theorem native_ticks (n : ℕ) (b : Bool) :
    let y:=VerifierMaskMatchedFlags.file n b
    (machine.run (machine.initial y []) (15*(11+4*n)+1)).control=.halt (HistoryCNF.binarySATLanguage y) := by
  simpa only [VerifierMaskMatchedFlags.file_length,VerifierMaskMatchedFlags.answer] using native n b

end PhysicalPnp.VerifierMaskMatchedFlagsNative
