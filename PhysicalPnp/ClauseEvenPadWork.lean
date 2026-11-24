import PhysicalPnp.ClauseEvenPadDegree
import PhysicalPnp.ClauseEnergyPolynomialCost

/-! A metered implementation materializes the input degrees once on an
indexed vector. Units charge clause/literal visits, bounded-size pad-row
operations, and dense name arithmetic and array accesses. The separate
serialization bound counts actual binary output bits. -/
namespace PhysicalPnp.ClauseEvenPad

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLinearFold (degree countRow)
open ClauseEnergyPolynomial (Meter)

def rowReport (i : Fin n) : CNF.Clause (Fin n) → Meter ℕ
  | []=>⟨0,0⟩
  | h::t=>let r:=rowReport i t
          ⟨r.value+(if h.1=i then 1 else 0),r.work+2⟩

theorem row_report (i : Fin n) (c : CNF.Clause (Fin n)) :
    (rowReport i c).value=countRow i c ∧ (rowReport i c).work=2*c.length := by
  induction c with
  | nil => exact ⟨rfl,rfl⟩
  | cons h t ih =>
    constructor
    · simp [rowReport,ih.1,countRow,List.count_cons,beq_iff_eq]
    · simp [rowReport,ih.2,Nat.mul_succ]

def degreeReport (i : Fin n) : Formula n → Meter ℕ
  | []=>⟨0,1⟩
  | h::t=>let a:=rowReport i h
          let r:=degreeReport i t
          ⟨a.value+r.value,a.work+r.work+2⟩

theorem degree_report (i : Fin n) (F : Formula n) :
    (degreeReport i F).value=degree F i ∧ (degreeReport i F).work=2*LocalCNF.records F+1 := by
  induction F with
  | nil => exact ⟨rfl,rfl⟩
  | cons c F ih =>
    obtain ⟨val,cost⟩ := row_report i c
    constructor
    · change (rowReport i c).value+(degreeReport i F).value=countRow i c+degree F i
      rw [val,ih.1]
    · change (rowReport i c).work+(degreeReport i F).work+2=2*(1+c.length+LocalCNF.records F)+1
      rw [cost,ih.2]
      omega

def degrees (F : Formula n) := Vector.ofFn (fun i=>(degreeReport i F).value)

def enabled (v : Vector ℕ n) (k : Key n) := decide (k.2≠2) || decide (v.get k.1%2=1)

theorem enabled_degrees (F : Formula n) : enabled (degrees F)=active F := by
  funext k
  simp [enabled,degrees,Vector.get,active,(degree_report ..).1]

def emit (v : Vector ℕ n) : List (Key n) → Meter (Formula (sites n))
  | []=>⟨[],1⟩
  | k::ks=>let r:=emit v ks
           if enabled v k then ⟨mounted k ++ r.value,r.work+64⟩ else ⟨r.value,r.work+4⟩

theorem emit_value (v : Vector ℕ n) (ks : List (Key n)) :
    (emit v ks).value=(ks.filter (enabled v)).flatMap mounted := by
  induction ks with
  | nil => rfl
  | cons k ks ih => cases h : enabled v k <;> simp [emit,h,List.filter_cons,ih]

theorem emit_work (v : Vector ℕ n) (ks : List (Key n)) : (emit v ks).work≤64*ks.length+1 := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    cases h : enabled v k <;> simp only [emit,h,Bool.false_eq_true,if_false,if_true,List.length_cons,Nat.mul_succ] <;> omega

def report (F : Formula n) : Meter (Formula (sites n)) :=
  let out:=emit (degrees F) (allKeys n)
  ⟨F.relabel (data n) ++ out.value,out.work+n*(2*LocalCNF.records F+3)+3*LocalCNF.records F+6*n+2⟩

theorem report_value (F : Formula n) : (report F).value=formula F := by
  simp only [report,emit_value,enabled_degrees,formula,keys]

theorem report_work (F : Formula n) :
    (report F).work≤(2*n+3)*LocalCNF.records F+201*n+3 := by
  have bound := emit_work (degrees F) (allKeys n)
  rw [show (allKeys n).length=n*3 from List.length_ofFn] at bound
  unfold report
  dsimp only
  nlinarith

theorem record_count (F : Formula n) :
    LocalCNF.records (formula F)=LocalCNF.records F+20*(keys F).length := by
  have cost : ∀s : Bool,LocalCNF.records (block s)=20 := by decide +kernel
  have every (ks : List (Key n)) : LocalCNF.records (ks.flatMap mounted)=20*ks.length := by
    induction ks with
    | nil => rfl
    | cons k ks ih => simp [mounted,cost,ih,Nat.mul_succ,Nat.add_comm]; omega
  simp [formula,every]

theorem serialized_bits (F : Formula n) :
    (HistoryCNF.serialize (formula F)).length≤1+(2*(22*n).size+3)*(LocalCNF.records F+60*n) := by
  have ks : (keys F).length≤n*3 := (List.length_filter_le ..).trans_eq (List.length_ofFn (f:=finProdFinEquiv.symm))
  have h := HistoryCNF.serialize_length (formula F)
  rw [record_count,congrArg Nat.size (resources F).1] at h
  have budget : 20*(keys F).length≤60*n := by omega
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left budget _)) 1)

end PhysicalPnp.ClauseEvenPad
