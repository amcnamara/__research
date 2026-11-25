import PhysicalPnp.IncidenceBagColorSATMenuNative
import PhysicalPnp.VerifierMaskHornPadding

/-! A public prefix fixes one Boolean value at every named coordinate.
A later request appends one named unit. The same native source-mask writer
used for the prefix also marks the request; the verifier compares its sign
with the earlier selected occurrences of that numerical name. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.Index

open Std.Sat
open VerifierMaskHornRecovery
open private spelled written from PhysicalPnp.FixedSearchLast
open private trace from PhysicalPnp.IncidenceBagColorSATMenuNative

def formula (s : Bits k) (i : Fin k) (b : Bool) : CNF (Fin k) := source s ++ [unit i b]
def word (s : Bits k) (i : Fin k) (b : Bool) : Word := HistoryCNF.serialize (formula s i b)

def stored (s : Bits k) : Word := VerifierMaskHornPadding.records (spelled (source s))
def request (i : Fin k) (b : Bool) : Word := HistoryCNF.serialize [unit i b]

theorem split (s : Bits k) (i : Fin k) (b : Bool) : word s i b=stored s ++ request i b := by
  rw [word,request,stored,←written,←written,VerifierMaskHornPadding.concat]
  simp only [formula,spelled,List.map_append]

theorem stored_file (s : Bits k) : stored s ++ [false]=file s := by
  calc
    _ = BinarySATRaw.code (spelled (source s) ++ []) := VerifierMaskHornPadding.concat _ []
    _ = file s := by rw [List.append_nil]; exact written _

theorem stored_length (s : Bits k) : (stored s).length+1=bitLength k := by
  simpa using (congrArg List.length (stored_file s)).trans (file_length s)

theorem stored_injective (k : ℕ) : Function.Injective (stored (k:=k)) := by
  intro s t same
  apply file_injective k
  rw [←stored_file,←stored_file,same]

/-- The two polarities share every bit of the request apart from its sign. -/
theorem request_bits (i : Fin k) (b : Bool) :
    request i b=[true,true] ++ b :: (BinarySATRaw.digitsCode i.val.bits ++ [false,false]) := by
  change true :: true :: b :: ((BinarySATRaw.digitsCode i.val.bits ++ [false]) ++ [false])=_
  simp [List.append_assoc]

theorem request_length (i : Fin k) (b : Bool) : (request i b).length=6+2*i.val.size := by
  rw [request,SerializedCNFSize.exact_size]
  have digits : SerializedCNFSize.digits i.val=i.val.size:=
    (SerializedCNFSize.digits_spec _).symm.trans (Nat.size_eq_bits_len _)
  simp [SerializedCNFSize.length,SerializedCNFSize.body,unit,digits]
  omega

theorem word_length (s : Bits k) (i : Fin k) (b : Bool) :
    (word s i b).length=bitLength k+5+2*i.val.size := by
  rw [split,List.length_append,request_length]
  have width:=stored_length s
  omega

theorem request_budget (i : Fin k) (b : Bool) : (request i b).length≤6+2*k.size := by
  rw [request_length]
  have digits:=Nat.size_le_size i.isLt.le
  omega

theorem eval_word (s a : Bits k) (i : Fin k) (b : Bool) :
    (formula s i b).eval a=true ↔ a=s ∧ s i=b := by
  have last : CNF.eval a [unit i b]=(a i==b) := by simp [unit,CNF.eval,CNF.Clause.eval]
  rw [formula,CNF.eval_append,Bool.and_eq_true,eval_iff,last,beq_iff_eq]
  exact ⟨fun ⟨h,y⟩=>⟨h,h ▸ y⟩,fun ⟨h,y⟩=>⟨h,h.symm ▸ y⟩⟩

theorem binary (s : Bits k) (i : Fin k) (b : Bool) : HistoryCNF.BinarySAT (word s i b) ↔ s i=b := by
  rw [word,HistoryCNF.serialize_sat_iff]
  exact ⟨fun ⟨a,ok⟩=>((eval_word s a i b).mp ok).2,fun eq=>⟨s,(eval_word s s i b).mpr ⟨rfl,eq⟩⟩⟩

theorem binary_value (s : Bits k) (i : Fin k) (b : Bool) :
    HistoryCNF.binarySATLanguage (word s i b)=(s i==b) := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,binary,beq_iff_eq]

theorem matched (s : Bits k) (i : Fin k) :
    HistoryCNF.BinarySAT (word s i (s i)) ∧ ¬HistoryCNF.BinarySAT (word s i (!(s i))) ∧
    ∃ pre post : Word,∀b,word s i b=pre++b::post := by
  refine ⟨(binary ..).mpr rfl,?_,stored s++[true,true],BinarySATRaw.digitsCode i.val.bits++[false,false],?_⟩
  · rw [binary]; cases s i <;> decide
  · intro b; rw [split,request_bits,List.append_assoc]

def reader (x : Word) := BinarySATVerifier.accepts x (Native.mask x)

theorem reader_inP : InP reader := Native.checked_inP

theorem reader_sound (x : Word) (ok : reader x=true) : HistoryCNF.BinarySAT x := by
  obtain ⟨F,parsed,model⟩:= SAT.Native.Witness.parses_model _ _ ok
  exact ⟨F,parsed,_,model⟩

private theorem positive (s : Bits k) (i : Fin k) (b : Bool) (eq : s i=b) :
    reader (word s i b)=true := by
  have last : SignStream.Trace Native.code .force (SignStream.truthTrace [unit i b] s) (.positive b) := by
    simp [SignStream.truthTrace,unit,eq]
    exact .cons rfl (.nil _)
  have all_ : SignStream.Trace Native.code .force (SignStream.truthTrace (formula s i b) s) (.positive b) := by
    rw [formula,SignStream.truthTrace,List.flatMap_append]
    exact (trace s (List.finRange k)).append last
  have full:=SignStream.full_output Native.code (formula s i b) s _ all_
  change Native.mask (word s i b)=VerifierMaskRigidity.fullMask (word s i b) (SignStream.onNat s) at full
  rw [reader,full]
  apply VerifierMaskRigidity.fullMask_accepts _ _ (HistoryCNF.parse_serialize _)
  simpa [CNF.eval_relabel,Function.comp_def,SignStream.onNat] using
    (eval_word s s i b).mpr ⟨rfl,eq⟩

/-- A fixed native polynomial-time rule decides all mixed instances directly
on their ordinary original binary files. -/
theorem read_word (s : Bits k) (i : Fin k) (b : Bool) : reader (word s i b)=(s i==b) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  exact ⟨fun h=>(binary ..).mp (reader_sound _ h),positive s i b⟩

theorem read_index (s : Bits k) (i : Fin k) : reader (stored s ++ request i true)=s i := by
  rw [←split,read_word]; simp

theorem native : ∃ (M : Machine) (p : Polynomial ℕ),∀ k (s : Bits k) (i : Fin k) (b : Bool),
    let x:=stored s ++ request i b
    (M.run (M.initial x []) (p.eval x.length)).control=.halt (s i==b) := by
  obtain ⟨M,p,runs⟩:=reader_inP
  exact ⟨M,p,fun k s i b=>by dsimp only; rw [←split,runs,read_word]⟩

end PhysicalPnp.IncidenceBag.Color.SAT.Menu.Index
