import PhysicalPnp.TourSwitchClauseRouter
import PhysicalPnp.SpectralRawFormula
import Mathlib.NumberTheory.Bertrand

/-! Compile a public CNF into one fixed port link and two commuting
permutations per distinct name. A control setting chooses one table per
name, simultaneously on all clause blocks. A sentinel block handles
the empty formula. Public block sizes are polynomial even for long clauses. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Equiv Equiv.Perm Std.Sat

def hits (c : CNF.Clause (Fin n)) (a : Fin n→Bool) := c.countP (fun l=>a l.1==l.2)
def part (c : CNF.Clause (Fin n)) (i : Fin n) (bit : Bool) :=
  c.countP (fun l=>decide (i=l.1) && (bit==l.2))

theorem hits_pos (c : CNF.Clause (Fin n)) (a : Fin n→Bool) : 0<hits c a ↔ c.eval a=true := by
  rw [hits,List.countP_pos_iff]
  exact List.any_eq_true.symm

theorem parts_sum (c : CNF.Clause (Fin n)) (a : Fin n→Bool) :
    ∑i,part c i (a i)=hits c a := by
  induction c with
  | nil => simp [part,hits]
  | cons l c ih =>
    have term (i : Fin n) : part (l::c) i (a i)=
        (if i=l.1 then (a l.1==l.2).toNat else 0)+part c i (a i) := by
      by_cases eq:i=l.1
      · subst i
        cases h:(a l.1==l.2) <;> simp [part,List.countP_cons,h,Nat.add_comm]
      · simp [part,List.countP_cons,eq]
    simp_rw [term]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),ih]
    cases h:(a l.1==l.2) <;> simp [hits,List.countP_cons,h,Nat.add_comm]

def port (b s : ℕ) : Block b→Phase s := Fin.cons 1 (fun _=>0)
def pulse (s : ℕ) (F : CNF (Fin n)) (i : Fin n) (bit : Bool) : Block F.length→Phase s :=
  Fin.cons 0 (fun j=>(part (F.get j) i bit : ℕ))
def countRow (s : ℕ) (F : CNF (Fin n)) (a : Fin n→Bool) : Block F.length→Phase s :=
  Fin.cons 1 (fun j=>(hits (F.get j) a : ℕ))

def program (s : ℕ) (F : CNF (Fin n)) (a : Fin n→Bool) : Perm (Site s F.length) :=
  TourSwitchLayers.runList (List.ofFn fun i=>rotate (pulse s F i (a i))) *
    (rotate (port F.length s) * bridge s F.length)

private theorem products (xs : List (Block b→Phase s)) :
    TourSwitchLayers.runList (xs.map rotate)=rotate (fun j=>(xs.map (fun r=>r j)).sum) := by
  induction xs with
  | nil => apply Equiv.ext; rintro ⟨x,j⟩; simp [TourSwitchLayers.runList,rotate_apply]
  | cons r xs ih => simp [TourSwitchLayers.runList,ih,rotate_add]

theorem program_eq (s : ℕ) (F : CNF (Fin n)) (a : Fin n→Bool) :
    program s F a=router (countRow s F a) := by
  let gates:=List.ofFn (fun i=>pulse s F i (a i))
  have mapped : List.ofFn (fun i=>rotate (pulse s F i (a i)))=gates.map rotate := by
    simp [gates,List.map_ofFn,Function.comp_def]
  rw [program,mapped,products,←mul_assoc,rotate_add,router]
  congr 2
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · simp [port,countRow,gates,List.map_ofFn,Function.comp_def,pulse]
  · simp only [port,countRow,gates,List.map_ofFn,Function.comp_apply,pulse,Fin.cons_succ,zero_add]
    rw [Fin.sum_ofFn]
    change (∑j,((part (F.get i) j (a j) : ℕ) : Phase s))=_
    rw [←Nat.cast_sum,parts_sum]

theorem commute (s : ℕ) (F : CNF (Fin n)) (i j : Fin n) (v w : Bool) :
    Commute (rotate (pulse s F i v)) (rotate (pulse s F j w)) := by
  unfold Commute SemiconjBy
  simp only [rotate_add,add_comm]

theorem row_active (s : ℕ) (F : CNF (Fin n)) (a : Fin n→Bool) (j : Fin F.length)
    (large : (F.get j).length<s+1) : countRow s F a j.succ≠0 ↔ (F.get j).eval a=true := by
  have bound : hits (F.get j) a<s+1 := (List.countP_le_length ..).trans_lt large
  rw [←hits_pos]
  change ((hits (F.get j) a : ℕ) : Fin (s+1))≠0 ↔ _
  rw [←Fin.val_ne_iff,Fin.val_natCast,Nat.mod_eq_of_lt bound]
  simp [Nat.pos_iff_ne_zero]

theorem program_iff (s : ℕ) (F : CNF (Fin n)) (a : Fin n→Bool)
    (prime : Nat.Prime (s+1)) (big : ∀c∈F,c.length<s+1) :
    (program s F a).IsCycleOn Set.univ ↔ F.eval a=true := by
  rw [program_eq,prime_iff _ prime,CNF.eval,List.all_eq_true]
  have row (j : Fin F.length) := row_active s F a j (big _ (List.get_mem ..))
  constructor
  · intro ok c hc
    obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hc
    exact (row j).1 (ok j.succ)
  · intro ok j
    refine Fin.cases ?_ (fun i=>(row i).2 (ok _ (List.get_mem ..))) j
    have two:=prime.two_le
    change (1 : Fin (s+1))≠0
    intro eq
    have := congrArg Fin.val eq
    simp [Fin.val_one',Nat.mod_eq_of_lt (show 1<s+1 by omega)] at this

def width (F : CNF (Fin n)) := (F.map List.length).foldr max 0

theorem width_ge (F : CNF (Fin n)) (c : CNF.Clause (Fin n)) (hc : c∈F) : c.length≤width F := by
  induction F with
  | nil => contradiction
  | cons d F ih =>
    rcases List.mem_cons.mp hc with eq|mem
    · subst c; exact le_max_left ..
    · exact (ih mem).trans (le_max_right ..)

theorem width_le (F : CNF (Fin n)) : width F≤(F.map List.length).sum := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    change max c.length (width F) ≤ c.length+(F.map List.length).sum
    exact max_le (Nat.le_add_right ..) (ih.trans (Nat.le_add_left ..))

def trialPrime (t p : ℕ) := decide (t+1<p ∧ Nat.Prime p)
def modulus (t : ℕ) := ((List.range (2*(t+1)+1)).find? (trialPrime t)).getD 2

theorem modulus_spec (t : ℕ) : Nat.Prime (modulus t) ∧ t+1<modulus t ∧ modulus t≤2*(t+1) := by
  obtain ⟨p,hp,lo,hi⟩:=Nat.exists_prime_lt_and_le_two_mul (t+1) (by omega)
  unfold modulus
  cases found:(List.range (2*(t+1)+1)).find? (trialPrime t) with
  | none =>
    exact False.elim (List.find?_eq_none.mp found p (List.mem_range.mpr (by omega))
      (decide_eq_true ⟨lo,hp⟩))
  | some q =>
    have check : trialPrime t q=true := List.find?_some found
    have good : t+1<q ∧ Nat.Prime q := of_decide_eq_true check
    have inside := List.mem_range.mp (List.mem_of_find?_eq_some found)
    exact ⟨good.2,good.1,by dsimp; omega⟩

def slots (F : CNF (Fin n)) := modulus (width F)-1
theorem slot_count (F : CNF (Fin n)) : slots F+1=modulus (width F) := by
  have :=(modulus_spec (width F)).2.1
  unfold slots
  omega

theorem full_cycle_iff (F : CNF (Fin n)) (a : Fin n→Bool) :
    (program (slots F) F a).IsCycleOn Set.univ ↔ F.eval a=true := by
  apply program_iff
  · rw [slot_count]; exact (modulus_spec _).1
  · intro c hc
    rw [slot_count]
    have :=(modulus_spec (width F)).2.1
    have :=width_ge F c hc
    omega

end PhysicalPnp.TourSwitchClauseRouter
