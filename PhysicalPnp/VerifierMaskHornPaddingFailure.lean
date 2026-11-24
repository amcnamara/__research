import PhysicalPnp.VerifierMaskHornPaddingCount
import PhysicalPnp.VerifierMaskHornSelect
import PhysicalPnp.TotalWitnessBitPins

/-! The actual bounded Horn search must delete every padded name once.
Ordinary dense packing is respected, even if an original clause already
mentions some of the same names. -/
namespace PhysicalPnp.VerifierMaskHornPadding
open Std.Sat
open VerifierMaskHornRecovery (HornAfter)
open VerifierMaskHornGraph (deletions orientation cover_decode)

theorem block_deletion (F : CNF (Fin v)) (D : Finset (Fin v)) (o : Fin v→Bool)
    (h : HornAfter F D o) (i : Fin v) (row : block i∈F) : i∈D := by
  by_contra kept
  have bound:=h _ row
  cases bit : o i <;> simp [block,kept,bit] at bound

theorem deletions_lower (r : ℕ) (F : CNF ℕ) (D : Finset (Fin (SpectralRawFormula.pack (rows r++F)).names.length))
    (o : Fin (SpectralRawFormula.pack (rows r++F)).names.length→Bool)
    (h : HornAfter (SpectralRawFormula.pack (rows r++F)).formula D o) : r≤D.card := by
  let p:=SpectralRawFormula.pack (rows r++F)
  have keys : Function.Injective p.names.get := fun _ _ eq=>(List.nodup_dedup _).get_inj_iff.mp eq
  have pairs : Function.Injective (fun l : Fin p.names.length×Bool=>(p.names.get l.1,l.2)) :=
    fun _ _ eq=>Prod.ext (keys (congrArg (fun p : ℕ×Bool=>p.1) eq)) (congrArg (fun p : ℕ×Bool=>p.2) eq)
  have subs : Finset.range r⊆D.image p.names.get := by
    intro i hi
    have hb : block i∈rows r++F := List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (Finset.mem_range.mp hi),rfl⟩)
    have occurs : i∈p.names := SpectralRawFormula.member _ (block i) (i,true) hb (by simp [block])
    obtain ⟨j,hj⟩:=List.mem_iff_get.mp occurs
    have at_j : p.names[j.val]=i := hj
    have inDense : block i∈p.formula.relabel p.names.get := by
      simpa [p,SpectralRawFormula.restore] using hb
    obtain ⟨c,hc,cname⟩:=List.mem_map.mp inDense
    have same : c=block j := (List.map_injective_iff.mpr pairs) (by
      simpa [CNF.Clause.relabel,block,at_j] using cname)
    exact Finset.mem_image.mpr ⟨j,block_deletion p.formula D o h j (same ▸ hc),hj⟩
  calc
    r=(Finset.range r).card := (Finset.card_range _).symm
    _≤_ := Finset.card_le_card subs
    _≤_ := Finset.card_image_le

/-- Failure is literal `none`, on satisfiable, unsatisfiable and malformed
inputs alike, for the unchanged public search budget. -/
theorem recover_none (r k : ℕ) (x : Word) (small : k<r) :
    VerifierMaskHornSelect.recover k (pad r x)=none := by
  cases raw : HistoryCNF.parse x with
  | none=>simp [VerifierMaskHornSelect.recover,SpectralRawFormula.parse,parse_pad,raw]
  | some F=>
    let p:=SpectralRawFormula.pack (rows r++F)
    have parsed : SpectralRawFormula.parse (pad r x)=some p := by simp [p,SpectralRawFormula.parse,parse_pad,raw]
    cases out : VerifierMaskHornSelect.recover k (pad r x) with
    | none=>rfl
    | some w=>
      obtain ⟨_,C,cover,short⟩:=(VerifierMaskHornSelect.raw_iff (k:=k) parsed).1 (by simp [out])
      obtain ⟨budget,valid⟩:=cover_decode p.formula C cover
      have forced:=deletions_lower r F (deletions C) (orientation C) valid
      omega

/-- Every fixed-budget obstruction has an ordinary native reduction. The
constant prefix belongs to the finite control and is independent of the input. -/
theorem writes_pad (r : ℕ) : MachineReduction.Writes (pad r) :=
  TotalWitnessBit.writes_prepend («prefix» r)

end PhysicalPnp.VerifierMaskHornPadding
