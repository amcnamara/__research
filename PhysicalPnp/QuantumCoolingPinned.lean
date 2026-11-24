import PhysicalPnp.ProductFieldCyclic
import PhysicalPnp.PairHiddenQuantumCold

/-! Prescribe one signed unit clause per bit in index order. Reading each
polarity from the ordinary serialized CNF gives its unique witness.
The logical Gibbs distribution of this family factors exactly. -/
namespace PhysicalPnp.QuantumCoolingPinned

open Std.Sat (CNF)
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev formula (w : Bits n) := ProductFieldCyclic.units w

theorem model_iff (w x : Bits n) : (formula w).eval x=true ↔ x=w := by
  simp only [formula, ProductFieldCyclic.units, CNF.eval, List.all_eq_true, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, CNF.Clause.eval, List.any_cons, List.any_nil,
    Bool.or_false, beq_iff_eq]
  exact funext_iff.symm

theorem records (w : Bits n) : LocalCNF.records (formula w)=2*n := by
  simp [formula, ProductFieldCyclic.units, LocalCNF.records, List.map_ofFn, Function.comp_def,
    List.ofFn_const, Nat.mul_comm]

theorem energy_eq (w x : Bits n) :
    HotReadout.violations (formula w) x=∑i, if x i=w i then 0 else 1 := by
  have rows (is : List (Fin n)) :
      HotReadout.violations (is.map (fun i => [(i,w i)])) x =
      (is.map (fun i => if x i=w i then 0 else 1)).sum := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      cases hi : x i <;> cases hw : w i <;>
        simp [HotReadout.violations,CNF.Clause.eval,hi,hw] at ih ⊢ <;> omega
  simpa only [formula, ProductFieldCyclic.units, ← List.sum_ofFn, List.ofFn_eq_map] using rows (List.finRange n)

theorem zero_iff (w x : Bits n) : HotReadout.violations (formula w) x=0 ↔ x=w :=
  (HotReadout.violations_zero ..).trans (model_iff w x)

theorem weight (w x : Bits n) (q : ℚ) :
    q^HotReadout.violations (formula w) x=∏ i, if x i=w i then 1 else q := by
  rw [energy_eq, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  by_cases yes : x i=w i <;> simp [yes]

theorem partition (w : Bits n) (q : ℚ) :
    Gibbs.partition (HotReadout.violations (formula w)) q=(1+q)^n := by
  simp only [Gibbs.partition, weight]
  rw [← Fintype.prod_sum (fun i (a : Bool) => if a=w i then (1:ℚ) else q)]
  have each (i : Fin n) : (∑ a : Bool, if a=w i then (1:ℚ) else q)=1+q := by
    cases h : w i <;> simp [Fintype.sum_bool,h,add_comm]
  simp only [each,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem ground_probability (w : Bits n) (q : ℚ) :
    (∑ x : Bits n, if HotReadout.violations (formula w) x=0 then q^HotReadout.violations (formula w) x else 0) /
      Gibbs.partition (HotReadout.violations (formula w)) q=1/(1+q)^n := by
  simp [zero_iff, partition, (zero_iff w w).mpr rfl]

/-! The transducer copies each polarity as it is encountered in the
canonical framed binary format. Its transition count includes the final
formula delimiter and its output contains one bit per input literal. -/
inductive Phase | top | clause | sign | tag | digit | done
  deriving DecidableEq

def next : Phase → Bool → Phase
  | .top, b => if b then .clause else .done
  | .clause, b => if b then .sign else .top
  | .sign, _ => .tag
  | .tag, b => if b then .digit else .clause
  | .digit, _ => .tag
  | .done, _ => .done

def scan (p : Phase) : Word → Word × ℕ
  | [] => ([],0)
  | b::bs =>
    let r := scan (next p b) bs
    (if p=.sign then b::r.1 else r.1, r.2+1)

theorem transitions (p : Phase) (bs : Word) : (scan p bs).2=bs.length := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp [scan,ih]

open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

private theorem skip_name (ds rest : Word) :
    (scan .tag (frame (fun b => [b]) ds ++ rest)).1=(scan .clause rest).1 := by
  induction ds with
  | nil => simp [frame,scan,next]
  | cons d ds ih => simpa [frame,scan,next] using ih

private theorem clause_signs (c : CNF.Clause ℕ) (rest : Word) :
    (scan .clause (frame emitLiteral c ++ rest)).1=c.map Prod.snd ++ (scan .top rest).1 := by
  induction c with
  | nil => simp [frame,scan,next]
  | cons lit c ih =>
    simp only [frame,emitLiteral,List.cons_append,List.append_assoc,List.map_cons]
    simp [scan,next,skip_name,ih]

private theorem signs (F : CNF ℕ) :
    (scan .top (emitFormula F)).1=F.flatMap (List.map Prod.snd) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    change (scan .clause (frame emitLiteral c ++ emitFormula F)).1=_
    simp [clause_signs,ih]

theorem ordinary_witness (w : Bits n) :
    let src := HistoryCNF.serialize (formula w)
    (scan .top src).1=List.ofFn w ∧ (scan .top src).2=src.length := by
  refine ⟨?_,transitions ..⟩
  rw [HistoryCNF.serialize,signs]
  simp [formula, ProductFieldCyclic.units, CNF.relabel, CNF.Clause.relabel, List.map_ofFn,
    List.ofFn_eq_map, Function.comp_def, List.flatMap_map]
  exact List.map_eq_flatMap.symm

theorem input_bound (w : Bits n) :
    (HistoryCNF.serialize (formula w)).length≤1+(2*n.size+3)*(2*n) := by
  simpa [records] using HistoryCNF.serialize_length (formula w)

end PhysicalPnp.QuantumCoolingPinned
