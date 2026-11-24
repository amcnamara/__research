import PhysicalPnp.FixedSearchCrossingFiles
import PhysicalPnp.QuantumCoolingPinned
import PhysicalPnp.SerializedCNFSize

/-! Satisfiable diagonal inputs for a crossing-sequence lower bound. Every
declared variable occurs under its usual canonical binary name 0,…,n−1.
Each half first lists n tautologies and then pins all n variables.
Thus both raw halves have the same width and a common long spacer. -/
namespace PhysicalPnp.FixedSearch.Positive

open Std.Sat (CNF)
open Crossing.Files (Payload)
open private frame emitFormula emitLiteral from PhysicalPnp.HistoryCNF
open private clause_size from PhysicalPnp.SerializedCNFSize
open private early late from PhysicalPnp.FixedSearchCrossingFiles

abbrev units (a : Payload n) := QuantumCoolingPinned.formula a

def taut (i : Fin n) : CNF.Clause (Fin n) := [(i,true),(i,false)]
def pad (n : ℕ) : CNF (Fin n) := List.ofFn taut

def halfFormula (a : Payload n) := pad n ++ units a
def formula (a b : Payload n) := halfFormula a ++ halfFormula b
def file (a b : Payload n) := HistoryCNF.serialize (formula a b)

private theorem taut_accepted (i : Fin n) (x : Payload n) : (taut i).eval x=true := by
  cases eq : x i <;> simp [taut,eq]

theorem pad_accepted (x : Payload n) : (pad n).eval x=true := by
  simp [pad,CNF.eval,List.all_eq_true,List.mem_ofFn,taut_accepted]

/-- The only diagonal model on all declared sites is the stated assignment;
matching clauses of opposite polarities refute each off-diagonal input. -/
theorem model_iff (a b x : Payload n) : (formula a b).eval x=true ↔ x=a ∧ x=b := by
  simp [formula,halfFormula,pad_accepted,QuantumCoolingPinned.model_iff]

theorem sat (a b : Payload n) : HistoryCNF.binarySATLanguage (file a b)=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  rw [file,HistoryCNF.binarySATLanguage_correct,HistoryCNF.serialize_sat_iff,decide_eq_true_eq]
  simp only [model_iff]
  exact ⟨fun ⟨_,ha,hb⟩ => ha.symm.trans hb,fun eq => ⟨a,rfl,eq⟩⟩

private def row (c : CNF.Clause (Fin n)) : Word := true :: frame emitLiteral (c.relabel Fin.val)

def bytes (F : CNF (Fin n)) : Word := F.flatMap row

theorem encode (F : CNF (Fin n)) : HistoryCNF.serialize F=bytes F++[false] := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change true::(frame emitLiteral (c.relabel Fin.val)++HistoryCNF.serialize cs)=_
    rw [ih]; simp [bytes,row,List.append_assoc]

def half (a : Payload n) := bytes (pad n) ++ bytes (units a)

theorem shape (a b : Payload n) : file a b=half a++half b++[false] := by
  simp [file,formula,halfFormula,half,encode,bytes,List.flatMap_append,List.append_assoc]

def digits (n : ℕ) := ∑i : Fin n,i.val.size

def unitWidth (n : ℕ) := 5*n+2*digits n
def gapWidth (n : ℕ) := 8*n+4*digits n
def length (n : ℕ) := 26*n+12*digits n

private theorem row_length (c : CNF.Clause (Fin n)) :
    (row c).length=2+(c.map (fun e => 3+2*e.1.val.size)).sum := by
  rw [row,List.length_cons,clause_size]
  have digits_eq (i : ℕ) : SerializedCNFSize.digits i=i.size :=
    (SerializedCNFSize.digits_spec i).symm.trans (Nat.size_eq_bits_len i)
  simp [SerializedCNFSize.body,digits_eq]; omega

private theorem ofFn_bytes (f : Fin n→CNF.Clause (Fin n)) :
    (bytes (List.ofFn f)).length=∑i,(row (f i)).length := by
  simp [bytes,List.length_flatMap,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem unit_size (a : Payload n) : (bytes (units a)).length=unitWidth n := by
  rw [show units a=List.ofFn (fun i => [(i,a i)]) from rfl,ofFn_bytes]
  simp only [row_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  simp [unitWidth,digits,Finset.sum_add_distrib,Finset.mul_sum]; ring

theorem gap_size (n : ℕ) : (bytes (pad n)).length=gapWidth n := by
  rw [pad,ofFn_bytes]
  simp only [row_length,taut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  calc
    _ = ∑i : Fin n, (8+4*i.val.size) := Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by simp [gapWidth,digits,Finset.sum_add_distrib,Finset.mul_sum]; exact Nat.mul_comm ..

theorem half_size (a : Payload n) : (half a).length=unitWidth n+gapWidth n := by simp [half,unit_size,gap_size,Nat.add_comm]

theorem file_length (a b : Payload n) : (file a b).length=length n+1 := by
  rw [shape]; simp [half_size,length,unitWidth,gapWidth]; omega

theorem bounds (n : ℕ) : length n ≤ n*(26+12*n.size) ∧ length n≤4*gapWidth n := by
  have total : digits n≤n*n.size := calc
    _ ≤ ∑ _i : Fin n,n.size := Finset.sum_le_sum (fun i _ => Nat.size_le_size i.isLt.le)
    _ = _ := by simp
  constructor
  · dsimp [length]
    calc
      _ ≤ 26*n+12*(n*n.size) := Nat.add_le_add_left (Nat.mul_le_mul_left _ total) _
      _ = _ := by ring
  · dsimp [length,gapWidth]; omega

def cuts (n : ℕ) : Finset ℤ :=
  Finset.Ico ((unitWidth n:ℤ)+gapWidth n) (((unitWidth n:ℤ)+gapWidth n)+gapWidth n)

theorem cut_count (n : ℕ) : (cuts n).card=gapWidth n := by simp [cuts,Int.card_Ico]

theorem before (a b : Payload n) (k : ℤ) (hk : k∈cuts n) (i : ℤ) (hi : i<k) :
    layout (file a b) [] i=layout (file a a) [] i := by
  have gap := Finset.mem_Ico.mp hk
  have expand (c d : Payload n) : file c d=(half c++bytes (pad n))++(bytes (units d)++[false]) := by
    rw [shape]; simp [half,List.append_assoc]
  rw [expand,expand]
  apply early
  rw [List.length_append,half_size,gap_size]; push_cast; omega

theorem after (a b : Payload n) (k : ℤ) (hk : k∈cuts n) (i : ℤ) (hi : k ≤ i) :
    layout (file a b) [] i=layout (file b b) [] i := by
  have gap := Finset.mem_Ico.mp hk
  rw [shape,shape,List.append_assoc,List.append_assoc]
  apply late _ _ _ ((half_size a).trans (half_size b).symm)
  rw [half_size]; push_cast; omega

theorem half_injective (n : ℕ) : Function.Injective (@half n) := by
  intro a b same
  have files : file a a=file a b := by rw [shape,shape,same]
  have va := congrArg HistoryCNF.binarySATLanguage files
  simpa [sat] using va.symm

/-- Returns the actual unique diagonal assignment as a raw word. The
number of data sites is computed by counting the four clause groups of
the public parsed file. The candidate can be checked on the full formula. -/
def candidate (x : Word) : Word :=
  let rows := ((HistoryCNF.parse x).map List.length).getD 0
  ((QuantumCoolingPinned.scan .top x).1.reverse.take (rows/4)).reverse

open private signs from PhysicalPnp.QuantumCoolingPinned

theorem candidate_eq (a b : Payload n) : candidate (file a b)=List.ofFn b := by
  have count : (formula a b).length=4*n := by
    simp [formula,halfFormula,pad,QuantumCoolingPinned.formula,ProductFieldCyclic.units]; omega
  have lastBits : (units b).flatMap (List.map Prod.snd)=List.ofFn b := by
    simp [QuantumCoolingPinned.formula,ProductFieldCyclic.units,List.ofFn_eq_map,List.flatMap_map,Function.comp_def]
    exact List.map_eq_flatMap.symm
  have signsF (F : CNF (Fin n)) : (F.relabel Fin.val).flatMap (List.map Prod.snd)=F.flatMap (List.map Prod.snd) := by
    simp [CNF.relabel,CNF.Clause.relabel,List.flatMap_map,Function.comp_def,List.map_map]
  have num : ((HistoryCNF.parse (file a b)).map List.length).getD 0=4*n := by
    rw [file,HistoryCNF.parse_serialize]
    change ((formula a b).map _).length=4*n
    simpa only [List.length_map] using count
  rw [candidate,num,show 4*n/4=n by omega,file,HistoryCNF.serialize,signs,signsF]
  simp only [formula,halfFormula,List.flatMap_append,lastBits,List.reverse_append,List.append_assoc]
  simp [List.take_append]

end PhysicalPnp.FixedSearch.Positive
