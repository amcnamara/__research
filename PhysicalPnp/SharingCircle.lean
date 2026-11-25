import PhysicalPnp.HistoryCNF
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-! A positive exact-one circle. Each window uses two data bits and a
separate copy of the third bit. Two further junctions with shared
auxiliaries enforce agreement between a data bit and its copy. -/

namespace PhysicalPnp.SharingCircle

open Std.Sat

abbrev Site (n : ℕ) := Fin n × Fin 4
abbrev Junction (n : ℕ) := Fin n × Fin 3
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

def data (i : Fin n) : Site n := (i,0)
def copy (i : Fin n) : Site n := (i,1)
def left (i : Fin n) : Site n := (i,2)
def right (i : Fin n) : Site n := (i,3)

structure Triple (V : Type) where
  a : V
  b : V
  c : V
  deriving DecidableEq

def Triple.sites (t : Triple V) := [t.a,t.b,t.c]
def Triple.Holds (t : Triple V) (x : V→Bool) := (x t.a).toNat+(x t.b).toNat+(x t.c).toNat=1

def Triple.rows (t : Triple V) : CNF V :=
  [[(t.a,true),(t.b,true),(t.c,true)],[(t.a,false),(t.b,false)],[(t.b,false),(t.c,false)],[(t.a,false),(t.c,false)]]

theorem Triple.checked (t : Triple V) (x : V→Bool) : t.rows.eval x=true ↔ t.Holds x := by
  cases ha:x t.a <;> cases hb:x t.b <;> cases hc:x t.c <;>
    simp [rows,Holds,CNF.eval,CNF.Clause.eval,ha,hb,hc]

def triple (e σ : Order n) (j : Junction n) : Triple (Site n) :=
  match j.2.val with
  | 0=>⟨data j.1,data (e j.1),copy (σ j.1)⟩
  | 1=>⟨data j.1,left j.1,right j.1⟩
  | _=>⟨copy j.1,left j.1,right j.1⟩

def Checks (e σ : Order n) (x : Site n→Bool) := ∀j,(triple e σ j).Holds x

def Reduced (e σ : Order n) (x : Fin n→Bool) :=
  ∀i,(x i).toNat+(x (e i)).toNat+(x (σ i)).toNat=1

theorem equal_copies (x : Site n→Bool) (ok : Checks e σ x) (i : Fin n) : x (copy i)=x (data i) := by
  have a:=ok (i,1)
  have b:=ok (i,2)
  change (x (data i)).toNat+(x (left i)).toNat+(x (right i)).toNat=1 at a
  change (x (copy i)).toNat+(x (left i)).toNat+(x (right i)).toNat=1 at b
  cases hc:x (copy i) <;> cases hd:x (data i) <;> simp_all [Bool.toNat] <;> omega

def lift (x : Fin n→Bool) (u : Site n) : Bool :=
  match u.2.val with | 0 | 1=>x u.1 | 2=>!(x u.1) | _=>false

theorem checks_lift (x : Fin n→Bool) (ok : Reduced e σ x) : Checks e σ (lift x) := by
  rintro ⟨i,t⟩
  fin_cases t
  · exact ok i
  all_goals cases h:x i <;> simp [Triple.Holds,triple,lift,data,copy,left,right,h]

theorem reduced_of_checks (x : Site n→Bool) (ok : Checks e σ x) : Reduced e σ (x ∘ data) := by
  intro i
  have win:=ok (i,0)
  change (x (data i)).toNat+(x (data (e i))).toNat+(x (copy (σ i))).toNat=1 at win
  rwa [equal_copies x ok] at win

def block (e σ : Order n) (i : Fin n) : CNF (Site n) :=
  (triple e σ (i,0)).rows ++ (triple e σ (i,1)).rows ++ (triple e σ (i,2)).rows

def formula (e σ : Order n) : CNF (Site n) := (List.finRange n).flatMap (block e σ)

theorem eval_iff (e σ : Order n) (x : Site n→Bool) : (formula e σ).eval x=true ↔ Checks e σ x := by
  have atEach : (formula e σ).eval x=true ↔ ∀i,(block e σ i).eval x=true := by
    change ((List.finRange n).flatMap (block e σ)).all (CNF.Clause.eval x)=true ↔ _
    simp only [CNF.eval,List.all_flatMap,List.all_eq_true,List.mem_finRange,true_implies]
  rw [atEach]
  simp only [block,CNF.eval_append,Bool.and_eq_true,Triple.checked]
  constructor
  · rintro h ⟨i,t⟩
    fin_cases t
    · exact (h i).1.1
    · exact (h i).1.2
    · exact (h i).2
  · exact fun h i=>⟨⟨h (i,0),h (i,1)⟩,h (i,2)⟩

def coded (e σ : Order n) : CNF (Fin (n*4)) := (formula e σ).relabel finProdFinEquiv
def word (e σ : Order n) : Word := HistoryCNF.serialize (coded e σ)

theorem word_iff (e σ : Order n) : HistoryCNF.BinarySAT (word e σ) ↔ ∃a,Reduced e σ a := by
  rw [word,HistoryCNF.serialize_sat_iff]
  constructor
  · rintro ⟨w,ok⟩
    exact ⟨_,reduced_of_checks _ ((eval_iff e σ _).mp (by simpa only [coded,CNF.eval_relabel] using ok))⟩
  · rintro ⟨a,ok⟩
    refine ⟨lift a ∘ finProdFinEquiv.symm,?_⟩
    rw [coded,CNF.eval_relabel]
    have eq : ((lift a ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv)=lift a :=
      funext (fun i=>congrArg (lift a) (finProdFinEquiv.symm_apply_apply i))
    rw [eq]; exact (eval_iff e σ _).mpr (checks_lift a ok)

theorem conservation (e σ : Order n) (a : Fin n→Bool) (ok : Reduced e σ a) :
    3*(∑i,(a i).toNat)=n := by
  have sum : (∑i : Fin n,((a i).toNat+(a (e i)).toNat+(a (σ i)).toNat))=∑ _ : Fin n,1 :=
    Finset.sum_congr rfl (fun i _=>ok i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at sum
  have first:=Equiv.sum_comp e (fun i=>(a i).toNat)
  have second:=Equiv.sum_comp σ (fun i=>(a i).toNat)
  omega

def rot (n : ℕ) : Order n := finRotate n
def straight (n : ℕ) : Order n := (rot n).trans (rot n)
def periodic (i : Fin n) : Bool := decide (i.val%3=0)

private theorem rotate_mod (divides : 3∣n) (i : Fin n) : (rot n i).val%3=(i.val+1)%3 := by
  obtain ⟨z,rfl⟩:=divides
  generalize eq : 3*z=n at i ⊢
  cases n with
  | zero=>exact i.elim0
  | succ t=>
    rw [rot,coe_finRotate]
    split_ifs with last
    · subst i; simp only [Fin.val_last]; omega
    · rfl

theorem periodic_model (n : ℕ) (divides : 3∣n) : Reduced (rot n) (straight n) periodic := by
  intro i
  have one:=rotate_mod divides i
  have two:=rotate_mod divides (rot n i)
  change (periodic i).toNat+(periodic (rot n i)).toNat+(periodic (rot n (rot n i))).toNat=1
  have num (u : ℕ) : (decide (u%3=0)).toNat=(if u%3=0 then 1 else 0) := by split_ifs <;> simp_all
  simp only [periodic,num]
  split_ifs <;> omega

theorem circle_iff (n : ℕ) : HistoryCNF.BinarySAT (word (rot n) (straight n)) ↔ 3∣n := by
  rw [word_iff]
  exact ⟨fun ⟨a,hit⟩=>⟨_,(conservation _ _ a hit).symm⟩,fun yes=>⟨_,periodic_model _ yes⟩⟩

end PhysicalPnp.SharingCircle
