import PhysicalPnp.VerifierMaskRigidityMarks

/-! A raw parser retaining high zero digits gives the full-truth occurrence
mask directly from the file and any supplied assignment on numeric names. -/
namespace PhysicalPnp.VerifierMaskRigidity

open Std.Sat
open BinarySATRaw (value meaning)
open private frame unframe readBit unframe_frame from PhysicalPnp.HistoryCNF

private def readLiteral : Word→Option (BinarySATRaw.Literal×Word)
  | []=>none
  | b::s=>do
    let (ds,tail)←unframe readBit s
    return ((ds,b),tail)

def spelling (x : Word) : Option BinarySATRaw.Formula :=
  match unframe (unframe readLiteral) x with | some (r,[])=>some r | _=>none

@[simp] theorem spelling_code (R : BinarySATRaw.Formula) : spelling (BinarySATRaw.code R)=some R := by
  have literal (l : BinarySATRaw.Literal) (tail : Word) :
      readLiteral (BinarySATRaw.literalCode l++tail)=some (l,tail) := by
    rcases l with ⟨ds,b⟩
    simp [BinarySATRaw.literalCode,BinarySATRaw.digitsCode,readLiteral,
      unframe_frame (fun b:Bool=>[b]) readBit (fun _ _=>rfl) ds tail]
  have row (c : List BinarySATRaw.Literal) (tail : Word) :=
    unframe_frame _ _ literal c tail
  have file:=unframe_frame _ _ row R []
  simp only [List.append_nil] at file
  change unframe (unframe readLiteral) (BinarySATRaw.code R)=some (R,[]) at file
  simp [spelling,file]

def fullMask (x : Word) (a : ℕ→Bool) : Word := match spelling x with
  | none=>[] | some R=>mask R (full R a)

@[simp] theorem fullMask_code (R : BinarySATRaw.Formula) (a : ℕ→Bool) :
    fullMask (BinarySATRaw.code R) a=mask R (full R a) := by simp [fullMask]

theorem fullMask_accepts (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x=some F)
    (a : ℕ→Bool) (sat : F.eval a=true) : BinarySATVerifier.accepts x (fullMask x a)=true := by
  obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff _ _).mp parsed
  simpa using full_accepts R a sat

theorem full_ext (R : BinarySATRaw.Formula) (a b : ℕ→Bool) :
    full R a=full R b ↔ ∀i∈SpectralRawFormula.names (meaning R),a i=b i := by
  constructor
  · intro eq i mem
    rcases List.mem_flatMap.mp (List.mem_dedup.mp mem) with ⟨c,hc,hi⟩
    obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hi
    obtain ⟨row,hrow,rfl⟩:=List.mem_map.mp hc
    obtain ⟨l,member,rfl⟩:=List.mem_map.mp hl
    obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hrow
    obtain ⟨k,rfl⟩:=List.mem_iff_get.mp member
    have flag:=congrFun (congrFun eq j) k
    let lit:=value ((R.get j).get k)
    change (a lit.1 == lit.2)=(b lit.1 == lit.2) at flag
    change a lit.1=b lit.1
    cases ha : a lit.1 <;> cases hb : b lit.1 <;> cases hs : lit.2 <;> simp_all
  · intro agree_
    funext j k
    let l:=(R.get j).get k
    have hc : (R.get j).map value∈meaning R := List.mem_map_of_mem (List.get_mem _ _)
    have hl : value l∈(R.get j).map value := List.mem_map_of_mem (List.get_mem _ _)
    exact congrArg (fun v=>v == (value l).2) (agree_ _ (SpectralRawFormula.member _ _ _ hc hl))

/-- Occurring names are precisely the assignment coordinates identified
by full-truth masks, regardless of whether the assignments satisfy. -/
theorem fullMask_eq_iff (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x=some F) (a b : ℕ→Bool) :
    fullMask x a=fullMask x b ↔ ∀i∈SpectralRawFormula.names F,a i=b i := by
  obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff _ _).mp parsed
  rw [fullMask_code,fullMask_code,(mask_injective R).eq_iff,full_ext]

end PhysicalPnp.VerifierMaskRigidity
