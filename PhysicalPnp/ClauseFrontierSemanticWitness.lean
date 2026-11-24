import PhysicalPnp.ClauseFrontierSemanticDecision
import PhysicalPnp.ClausePairBlindRestriction

/-! Test a proposed inclusion on arbitrary residual CNFs by asking SAT for a
counterexample. A fresh Boolean per row of the right formula selects a
clause that all of its literals must fail. -/
namespace PhysicalPnp.ClauseFrontierSemantic

open Std.Sat (CNF)
open LocalCNF (records each)
open OptimalCertificates (complement InCoNP NPEqualsCoNP)

private def failures (j : Fin k) (c : CNF.Clause α) : CNF (α ⊕ Fin k) :=
  c.map fun l=>[(Sum.inr j,false),(Sum.inl l.1,!l.2)]

/-- One selector may suffice. Multiple selected failing rows are permitted. -/
def difference (A B : CNF α) : CNF (α⊕Fin B.length) :=
  A.relabel Sum.inl ++ [List.ofFn (fun j=>((Sum.inr j : α⊕Fin B.length),true))] ++
    each (fun j=>failures j (B.get j))

private theorem failures_iff (j : Fin k) (c : CNF.Clause α) (z : α⊕Fin k→Bool) :
    (failures j c).eval z=true ↔ (z (.inr j)=true → c.eval (z ∘ Sum.inl)=false) := by
  induction c with
  | nil=>simp [failures]
  | cons l c ih=>
    change (((z (Sum.inr j) == false || (z (Sum.inl l.1) == !l.2 || false)) &&
      (failures j c).eval z)=true) ↔ _
    rw [Bool.and_eq_true_iff,ih,CNF.Clause.eval_cons]
    simp only [Function.comp_apply]
    cases z (.inr j) <;> cases z (.inl l.1) <;> cases l.2 <;> simp

theorem difference_iff (A B : CNF α) :
    (∃z,(difference A B).eval z=true) ↔ ∃x,A.eval x=true ∧ B.eval x=false := by
  have shape (z : α⊕Fin B.length→Bool) : (difference A B).eval z=true ↔
      (A.eval (z ∘ Sum.inl)=true ∧ ∃j,z (Sum.inr j)=true) ∧
        ∀j,z (Sum.inr j)=true → (B.get j).eval (z ∘ Sum.inl)=false := by
    simp [difference,CNF.eval_append,LocalCNF.eval_each,failures_iff,
      CNF.Clause.eval,List.any_eq_true,List.mem_ofFn,and_assoc]
  constructor
  · rintro ⟨z,ok⟩
    obtain ⟨⟨yes,⟨j,selected⟩⟩,all_⟩:=(shape z).mp ok
    refine ⟨_,yes,Bool.eq_false_iff.mpr ?_⟩
    intro h
    have row := List.all_eq_true.mp h (B.get j) (List.get_mem ..)
    exact Bool.noConfusion (row.symm.trans (all_ j selected))
  · rintro ⟨a,yes,no⟩
    have bad : ∃c∈B,c.eval a=false := by simpa [CNF.eval] using no
    obtain ⟨c,hc,empty⟩:=bad
    obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hc
    let z : α⊕Fin B.length→Bool := Sum.elim a (fun i=>decide (i=j))
    refine ⟨z,(shape z).mpr ⟨⟨yes,⟨j,by simp [z]⟩⟩,?_⟩⟩
    intro i active
    have h : i=j := by simpa [z] using active
    exact h ▸ empty

private theorem records_flat (cs : List (CNF α)) : records cs.flatten=(cs.map records).sum := by
  induction cs with | nil=>rfl | cons c cs ih=>simp [ih]

private theorem failures_records (j : Fin k) (c : CNF.Clause α) :
    records (failures j c)=3*c.length := by
  simp [records,failures,List.map_map,Function.comp_def,List.map_const',Nat.mul_comm]

theorem difference_records (A B : CNF α) :
    records (difference A B)=records A+1+B.length+3*(B.map List.length).sum := by
  have image : List.ofFn (fun j : Fin B.length=>3*(B.get j).length)=(B.map List.length).map (3*·) := by
    conv_rhs => rw [←List.ofFn_get B,List.map_ofFn,List.map_ofFn]
    rfl
  have tail : records (each fun j : Fin B.length=>failures j (B.get j))=3*(B.map List.length).sum := by
    rw [each,records_flat,List.map_ofFn]
    change (List.ofFn (fun j : Fin B.length=>records (failures j (B.get j)))).sum=_
    simp only [failures_records,image,List.map_map,Function.comp_def,List.sum_map_mul_left]
  rw [difference,LocalCNF.records_append,LocalCNF.records_append,LocalCNF.records_relabel,tail]
  simp [records]; omega

def differenceFile (A B : CNF (Fin n)) : Word :=
  HistoryCNF.serialize ((difference A B).relabel finSumFinEquiv)

theorem difference_file_iff (A B : CNF (Fin n)) :
    HistoryCNF.BinarySAT (differenceFile A B) ↔ ∃x,A.eval x=true ∧ B.eval x=false := by
  rw [differenceFile,HistoryCNF.serialize_sat_iff,←difference_iff]
  exact ⟨fun ⟨w,h⟩=>⟨w ∘ finSumFinEquiv,by simpa only [CNF.eval_relabel] using h⟩,
    fun ⟨w,h⟩=>⟨w ∘ finSumFinEquiv.symm,by simpa [Function.comp_def] using h⟩⟩

theorem difference_file_size (A B : CNF (Fin n)) :
    (differenceFile A B).length ≤ 1+(2*(n+B.length).size+3)*
      (records A+1+B.length+3*(B.map List.length).sum) := by
  simpa only [differenceFile,LocalCNF.records_relabel,difference_records] using
    (HistoryCNF.serialize_length ((difference A B).relabel finSumFinEquiv))

/-- The two calls for full equality exchange the roles of left and right. -/
theorem generic_inclusion (F : CNF (Fin n)) (i : Fin n) (l r : Bool) :
    Included F i l r ↔ ¬HistoryCNF.BinarySAT
      (differenceFile (ClausePairBlindRestriction.restrict F i l) (ClausePairBlindRestriction.restrict F i r)) := by
  simp only [difference_file_iff,ClausePairBlindRestriction.eval_restrict,Included,branch]
  constructor
  · rintro yes ⟨x,left,right⟩
    exact Bool.noConfusion ((yes x left).symm.trans right)
  · intro no x left
    exact Bool.eq_true_of_not_eq_false (fun right=>no ⟨x,left,right⟩)

/-- A polynomial native verifier for equality on just the promised images
exists exactly when NP is closed under complement. -/
theorem np_iff : (∃ Q : Language,InNP Q ∧ Correct Q) ↔ NPEqualsCoNP := by
  constructor
  · rintro ⟨Q,cert,exactly⟩
    have no:=TotalWitnessBit.np_preimage reduce Native.writes_reduce cert
    rw [raw_reduction Q exactly] at no
    exact TotalWitnessBit.npconp_iff_tagged.mpr ((TotalWitnessBit.tagged_iff _).mpr
      ⟨BinarySATMembership.inNP,no⟩)
  · intro closed
    have yes:=TotalWitnessBit.sat_preimage _ (TotalWitnessBit.writes_pin false)
    exact ⟨pinReader,(closed _).mp yes,pin_correct⟩

end PhysicalPnp.ClauseFrontierSemantic
