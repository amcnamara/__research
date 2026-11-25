import PhysicalPnp.FoldedSAT
import PhysicalPnp.SerializedCNFSize

/-! Raw files with one tautological binary clause per declared variable.
The dense parser recovers every name in its original order, including both
occurrences of the final identifier. -/
namespace PhysicalPnp.FoldedSAT.MeshFiles

open Std.Sat
open RobustWitness (Formula guards load)

/-- The empty member is the one-bit encoding of the empty formula. -/
def file (n : ℕ) : Word := HistoryCNF.serialize (guards n)

def packed (n : ℕ) := SpectralRawFormula.pack ((guards n).relabel Fin.val)

theorem parsed (n : ℕ) : SpectralRawFormula.parse (file n)=some (packed n) := by
  simp [SpectralRawFormula.parse,file,packed,HistoryCNF.parse_serialize]

private def rows (is : List (Fin n)) : Formula n := is.map (fun i=>[(i,true),(i,false)])
private theorem all_rows (n : ℕ) : guards n=rows (List.finRange n) := List.ofFn_eq_map

private theorem keys (is : List (Fin n)) (nd : is.Nodup) :
    SpectralRawFormula.names ((rows is).relabel Fin.val)=is.map Fin.val := by
  induction is with
  | nil=>rfl
  | cons i is ih=>
    obtain ⟨absent,rest⟩:=List.nodup_cons.mp nd
    have tail : (SpectralRawFormula.occurrences ((rows is).relabel Fin.val)).dedup=is.map Fin.val:=ih rest
    change (i.val::i.val::SpectralRawFormula.occurrences ((rows is).relabel Fin.val)).dedup=i.val::is.map Fin.val
    rw [List.dedup_cons_of_mem (by simp),List.dedup_cons_of_not_mem'
      (by rw [tail];exact fun h=>absent ((List.mem_map_of_injective Fin.val_injective).mp h)),tail]

theorem directory (n : ℕ) : (packed n).names=List.range n := by
  change SpectralRawFormula.names ((guards n).relabel Fin.val)=_
  rw [all_rows,keys _ (List.nodup_finRange n),List.map_coe_finRange]

theorem names (n : ℕ) : (load (file n)).names=n := by
  rw [load,parsed]
  exact (congrArg List.length (directory n)).trans List.length_range

open private guards_true from PhysicalPnp.RobustWitnessField

theorem all_models (n : ℕ) : ∀s,(load (file n)).source.eval s=true := by
  rw [load,parsed]
  intro s
  let F:=(guards n).relabel Fin.val
  change (SpectralRawFormula.pack F).formula.eval s=true
  let u:=SpectralRawFormula.extend (SpectralRawFormula.pack F) s
  have check:=CNF.eval_relabel (SpectralRawFormula.pack F).names.get u (SpectralRawFormula.pack F).formula
  change ((SpectralRawFormula.pack F).formula.relabel (SpectralRawFormula.pack F).names.get).eval u=
    (SpectralRawFormula.pack F).formula.eval (SpectralRawFormula.restrict (SpectralRawFormula.pack F) u) at check
  rw [SpectralRawFormula.restore,SpectralRawFormula.restrict_extend] at check
  rw [←check,CNF.eval_relabel];exact guards_true _

theorem models (n : ℕ) : Fintype.card {s // (load (file n)).source.eval s=true}=2^n := by
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (all_models n)),Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,names]

theorem sat (n : ℕ) : HistoryCNF.BinarySAT (file n) :=
  (HistoryCNF.serialize_sat_iff _).mpr ⟨fun _=>false,guards_true _⟩

/-- Exact serialized length, with the numeric name spelling charged for both literals. -/
theorem bits (n : ℕ) : (file n).length=1+8*n+4*((List.finRange n).map (fun i=>i.val.size)).sum := by
  have size (is : List (Fin n)) : ((rows is).map (fun c=>2+SerializedCNFSize.body c)).sum=
      8*is.length+4*(is.map (fun i=>i.val.size)).sum := by
    induction is with
    | nil=>rfl
    | cons i is ih=>
      have digit : SerializedCNFSize.digits i.val=i.val.size :=
        (SerializedCNFSize.digits_spec i.val).symm.trans (Nat.size_eq_bits_len _)
      change 2+SerializedCNFSize.body [(i,true),(i,false)]+((rows is).map (fun c=>2+SerializedCNFSize.body c)).sum=_
      rw [ih];simp only [SerializedCNFSize.body,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,digit];omega
  rw [file,SerializedCNFSize.exact_size,SerializedCNFSize.length,all_rows,size,List.length_finRange]
  omega

theorem file_length (n : ℕ) : (file n).length ≤ 1+8*n+4*n*n.size := by
  have sum (is : List (Fin n)) : (is.map (fun i=>i.val.size)).sum ≤ is.length*n.size := by
    induction is with
    | nil=>simp
    | cons i is ih=>
      have digits : i.val.size≤n.size := Nat.size_le_size i.isLt.le
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega
  have le_:=sum (List.finRange n)
  rw [List.length_finRange] at le_
  rw [bits,Nat.mul_assoc];omega

theorem polynomial_length (n : ℕ) : (file n).length≤1+8*n+4*n^2 := by
  have s : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self
  have bound:=Nat.mul_le_mul_left (4*n) s
  calc _ ≤ _ := file_length n
       _ ≤ _ := by rw [pow_two];nlinarith

end PhysicalPnp.FoldedSAT.MeshFiles
