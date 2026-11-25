import PhysicalPnp.ClauseDecisionMass

/-! An indexed work meter for the public resolvent test. It includes
original clause partitioning, copying the left parent, list scans and
all complementary-literal comparisons. The largest intermediate clause
is bounded by the lengths of its two parents. -/

namespace PhysicalPnp.ClauseDecisionMass

open Std.Sat
open ClauseEnergyPolynomial (Meter)
open ClauseSparseEliminate (bins Move Bins)
open private probe probe_spec partReport part_work part_value from PhysicalPnp.ClauseSparseEliminateWork
variable {V : Type*} [DecidableEq V]

private def visit (op : Bool→Bool→Bool) (start : Bool) (f : α→Meter Bool) : List α→Meter Bool
  | [] => ⟨start,1⟩
  | a::as =>
    let head:=f a
    let tail:=visit op start f as
    ⟨op head.value tail.value,head.work+tail.work+2⟩

private theorem visit_all (f : α→Meter Bool) (as : List α) :
    (visit (· && ·) true f as).value=as.all (fun a=>(f a).value) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [visit,ih]

private theorem visit_any (f : α→Meter Bool) (as : List α) :
    (visit (· || ·) false f as).value=as.any (fun a=>(f a).value) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [visit,ih]

private theorem visit_work (op : Bool→Bool→Bool) (start : Bool) (f : α→Meter Bool) (as : List α)
    (t : ℕ) (cap : ∀a∈as,(f a).work≤t) : (visit op start f as).work≤as.length*(t+2)+1 := by
  induction as with
  | nil => simp [visit]
  | cons a as ih =>
    have h:=cap a (by simp)
    have b:=ih fun i mem=>cap i (by simp [mem])
    simp only [visit,List.length_cons,Nat.succ_mul]; omega

private def tautReport (c : CNF.Clause V) := visit (· || ·) false (fun l=>probe (opposite l) c) c

private theorem taut_value (c : CNF.Clause V) : (tautReport c).value=taut c := by
  simp [tautReport,taut,visit_any,(probe_spec ..).1]

private theorem taut_work (c : CNF.Clause V) :
    (tautReport c).work≤c.length*(3*c.length+3)+1 :=
  visit_work _ _ _ _ (3*c.length+1) (fun l _=>(probe_spec (opposite l) c).2)

private def pairReport (c d : CNF.Clause V) : Meter Bool :=
  let t:=tautReport (c++d)
  ⟨t.value,t.work+2*c.length+1⟩

private theorem pair_work (c d : CNF.Clause V) (r : ℕ) (lc : c.length≤r) (ld : d.length≤r) :
    (pairReport c d).work≤16*(r+1)^2 := by
  have init:=taut_work (c++d)
  rw [List.length_append] at init
  have cap:=Nat.mul_le_mul (show c.length+d.length≤2*r by omega)
    (show 3*(c.length+d.length)+3≤6*r+3 by omega)
  change (tautReport (c++d)).work+2*c.length+1≤_
  nlinarith

private def testReport (s : Bins V) :=
  visit (· && ·) true (fun c=>visit (· && ·) true (pairReport c) s.negative) s.positive

private theorem test_value (s : Bins V) : (testReport s).value=transparent s := by
  simp [testReport,visit_all,transparent,pairReport,taut_value]

omit [DecidableEq V] in
private theorem row_le (F : CNF V) (c : CNF.Clause V) (mem : c∈F) : c.length≤LocalCNF.records F := by
  induction F with
  | nil => contradiction
  | cons d ds ih =>
    change c.length≤1+d.length+LocalCNF.records ds
    rcases List.mem_cons.mp mem with rfl|rest
    · omega
    · have h:=ih rest; omega

private theorem bin_records (F : CNF V) (u : V) :
    LocalCNF.records (bins u F).kept+LocalCNF.records (bins u F).positive+
        LocalCNF.records (bins u F).negative ≤ LocalCNF.records F := by
  have h:=ClauseSparseEliminate.bins_cost F u 1 (fun _=>1)
  have m:=ClauseSparseEliminate.charge_mono 1 (ClauseSparseEliminate.without u (fun _=>1)) (fun _=>1)
    (fun l=>by unfold ClauseSparseEliminate.without;split <;> omega) F
  simp only [ClauseSparseEliminate.records_eq] at h m
  exact h.trans m

private theorem test_work (s : Bins V) (r : ℕ) (ps : LocalCNF.records s.positive≤r)
    (ns : LocalCNF.records s.negative≤r) :
    (testReport s).work≤r*(r*(16*(r+1)^2+2)+3)+1 := by
  let w:=16*(r+1)^2
  have pp:= (LocalCNF.counts_le_records s.positive).1.trans ps
  have nn:= (LocalCNF.counts_le_records s.negative).1.trans ns
  have inner (c : CNF.Clause V) (hit : c∈s.positive) :
      (visit (· && ·) true (pairReport c) s.negative).work≤r*(w+2)+1 :=
    (visit_work _ _ _ _ w (fun d hd=>pair_work c d r ((row_le _ _ hit).trans ps)
      ((row_le _ _ hd).trans ns))).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ nn) 1)
  exact (visit_work _ _ _ _ (r*(w+2)+1) inner).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ pp) 1)

def eraseReport (F : CNF V) (u : V) : Meter (Option (Move V)) :=
  let part:=partReport u F
  let test:=testReport part.value
  ⟨if test.value then some ⟨part.value.kept,part.value.positive⟩ else none,part.work+test.work+3⟩

theorem erase_value (F : CNF V) (u : V) : (eraseReport F u).value=erase F u := by
  simp [eraseReport,erase,test_value,part_value]

theorem erase_work (F : CNF V) (u : V) : (eraseReport F u).work≤32*(LocalCNF.records F+1)^4 := by
  let r:=LocalCNF.records F
  have split_:=bin_records F u
  have pos : LocalCNF.records (bins u F).positive≤r:=by dsimp [r];omega
  have neg : LocalCNF.records (bins u F).negative≤r:=by dsimp [r];omega
  have rows:=test_work (bins u F) r pos neg
  have fromFile : (partReport u F).work≤9*r+1:=part_work u F
  simp only [eraseReport,part_value]
  change (partReport u F).work+(testReport (bins u F)).work+3≤32*(r+1)^4
  nlinarith

end PhysicalPnp.ClauseDecisionMass
