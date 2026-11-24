import PhysicalPnp.ClauseThermalHiddenTriple
import PhysicalPnp.ClauseRegularPadDegree

/-! Give every occupied site a public numerical address of exactly the same
bit width. All hidden triples and both verdicts now have the same binary
file length, even if that additional resource is supplied to the observer. -/
namespace PhysicalPnp.ClauseThermalHiddenTriple

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open SerializedCNFSize (digits body)

def offset (v : ℕ) := 2^v.size

def address (v : ℕ) : Fin v ↪ Fin (2*offset v) where
  toFun i := ⟨offset v+i.val,by have h : v<offset v := Nat.lt_size_self v; have := i.isLt; omega⟩
  inj' := fun i j eq=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

theorem address_bits (i : Fin v) : digits (address v i).val=v.size+1 := by
  have below : (address v i).val < 2^(v.size+1) := by
    rw [pow_succ]
    have h : v<2^v.size := Nat.lt_size_self v
    change 2^v.size+i.val<_
    omega
  have above : 2^v.size≤(address v i).val := Nat.le_add_right _ _
  have h := Nat.le_antisymm (Nat.size_le.mpr below) (Nat.succ_le_of_lt (Nat.lt_size.mpr above))
  exact (SerializedCNFSize.digits_spec _).symm.trans ((Nat.size_eq_bits_len _).trans h)

def uniformFile (T : Triple n) (yes : Bool) := HistoryCNF.serialize ((form T yes).relabel (address _))

private theorem relabel_sat (F : Formula v) (e : Fin v ↪ Fin d) :
    (∃y,(F.relabel e).eval y=true) ↔ ∃x,F.eval x=true := by
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y∘e,(CNF.eval_relabel ..).symm.trans h⟩
  · rintro ⟨x,h⟩
    let y := Function.extend e x (fun _=>false)
    have back : y∘e=x := funext (e.injective.extend_apply x (fun _=>false))
    exact ⟨y,(CNF.eval_relabel ..).trans (back ▸ h)⟩

theorem uniform_sat (T : Triple n) (yes : Bool) : HistoryCNF.BinarySAT (uniformFile T yes) ↔ yes=true := by
  rw [uniformFile,HistoryCNF.serialize_sat_iff,relabel_sat,←HistoryCNF.serialize_sat_iff]
  exact file_sat T yes

theorem all_sites (T : Triple n) (yes : Bool) (j : Fin (ClauseRegularPad.sites n)) (b : Bool) :
    ∃c∈form T yes,(j,b)∈c := by
  obtain ⟨c,hc,_,_,_,pos,_⟩ := ClauseRegularPad.two_rows (core T yes) j b
  exact ⟨c,hc,pos⟩

def bitLength (n : ℕ) := 1+(8+12*n)*(2+3*(3+2*((ClauseRegularPad.sites n).size+1)))

theorem uniform_length (T : Triple n) (yes : Bool) : (uniformFile T yes).length=bitLength n := by
  let v := ClauseRegularPad.sites n
  let per := 2+3*(3+2*(v.size+1))
  let F := form T yes
  have row (c : CNF.Clause (Fin v)) (hc : c∈F) : 2+body (c.relabel (address v))=per := by
    have len := ((shape T yes) c hc).2
    simp [body,CNF.Clause.relabel,List.map_map,Function.comp_def,address_bits,List.map_const',
      List.sum_replicate_nat,len,per]
    ring
  rw [uniformFile,SerializedCNFSize.exact_size]
  change 1+((F.map (CNF.Clause.relabel (address v))).map (fun c=>2+body c)).sum=_
  simp only [List.map_map,Function.comp_def]
  rw [List.map_congr_left (g:=fun _=>per) row,List.map_const',List.sum_replicate_nat]
  change 1+(form T yes).length*per=_
  rw [resources]
  rfl

end PhysicalPnp.ClauseThermalHiddenTriple
