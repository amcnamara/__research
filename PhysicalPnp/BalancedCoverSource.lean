import PhysicalPnp.WiringSATTriplesRaw
import Mathlib.InformationTheory.Hamming

/-! A doubled cover with the correct anchors on satisfiable duplicate-literal
clauses. Each clause is (v ∨ v). At scale two, both literal occurrences
may supply one unit, even though every Boolean solution forces v true. -/
namespace PhysicalPnp.BalancedCoverSource
open Std.Sat (CNF)
open LocalReferenceSpin (Formula Occ literal)
open SharingCircle (Triple)
open WiringSATTriples

def clause : CNF.Clause (Fin 1) := [(0,true),(0,true)]
def clauses (k : ℕ) : Formula 1 := List.replicate (k+1) clause

theorem atClause (k : ℕ) (c : Fin (clauses k).length) : (clauses k)[c]=clause :=
  List.eq_of_mem_replicate (List.getElem_mem c.isLt)
theorem lengths (k : ℕ) (c : Fin (clauses k).length) : (clauses k)[c].length=2 := by rw [atClause];rfl
theorem lit (k : ℕ) (g : Occ (clauses k)) : literal (clauses k) g=(0,true) := by
  obtain ⟨c,j⟩ := g
  have mem : literal (clauses k) ⟨c,j⟩∈(clauses k)[c] := List.getElem_mem j.isLt
  rw [atClause] at mem
  simpa only [clause,List.mem_cons,List.not_mem_nil,or_false,or_self] using mem

theorem eval_eq (k : ℕ) (x : Fin 1→Bool) : (clauses k).eval x=x 0 := by
  cases h:x 0 <;> simp [clauses,clause,CNF.eval,CNF.Clause.eval,List.replicate_succ,h]

def Rows (F : List (Triple V)) (x : V→ℤ) := ∀t∈F,x t.a+x t.b+x t.c=2
def Split (F : List (Triple V)) (x : V→ℤ) := ∃a b : V→Bool,Checks F a ∧ Checks F b ∧
  ∀s,(a s).toNat+(b s).toNat=x s

def setting (k : ℕ) : Site (clauses k)→ℤ
  | .inl i => if i=0 then 2 else 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl (p,s))) => if s then p.2.val else 2-(p.2.val:ℤ)
  | .inr (.inr (.inr (g,i))) => if i=0 then 1 else if i=1 then 0 else g.2.val

theorem anchors_correct (k : ℕ) (i : Fin 4) : setting k (fixed (clauses k) i)=if i=0 then 2 else 0 := rfl

theorem setting_range (k : ℕ) (v : Site (clauses k)) : 0≤setting k v ∧ setting k v≤2 := by
  rcases v with i|(⟨j,s⟩|(⟨⟨c,p⟩,s⟩|⟨⟨c,p⟩,i⟩))
  · simp only [setting];split <;> norm_num
  · change 0≤(1:ℤ) ∧ (1:ℤ)≤2
    norm_num
  · have lim:=lengths k c
    cases s <;> simp only [setting,Bool.false_eq_true,if_false,if_true] <;> omega
  · have t : p.val<2 := p.isLt.trans_le (lengths k c).le
    fin_cases i <;> simp [setting]
    omega

theorem setting_rows (k : ℕ) : Rows (compile (clauses k)) (setting k) := by
  simp only [Rows,compile,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    List.mem_finRange,stage_mem,occurrence_mem,true_implies]
  constructor
  · constructor
    · constructor
      · constructor
        · simp [anchors,fixed,setting]
        · intro i;rfl
      · intro p;simp [stagePair,stage,fixed,setting]
    · intro c
      have h : ((clauses k)[c.val].length:ℤ)=2 := by exact_mod_cast lengths k c
      simp [pins,stage,fixed,setting,h]
  · rintro ⟨c,j⟩
    simp [gate,before,after_,lit,aux,data,stage,setting];omega

def neg (k : ℕ) := data (clauses k) 0 false

private theorem model_neg (k : ℕ) (a : Site (clauses k)→Bool) (good : Checks (compile (clauses k)) a) :
    a (neg k)=false := by
  obtain ⟨yes,unique⟩:=reconstruct (clauses k) a good
  rw [eval_eq] at yes
  have s := congrFun unique (neg k)
  change a (neg k)=(!(project (clauses k) a 0)) at s
  rwa [yes] at s

theorem split_neg (k : ℕ) (z : Site (clauses k)→ℤ) (h : Split (compile (clauses k)) z) : z (neg k)=0 := by
  obtain ⟨a,b,ha,hb,total⟩ := h
  simpa only [model_neg k a ha,model_neg k b hb,Bool.toNat_false,Nat.cast_zero,zero_add] using (total (neg k)).symm

theorem blocked_start (k : ℕ) : ¬Split (compile (clauses k)) (setting k) := by
  intro h
  exact (by decide : (1:ℤ)≠0) (split_neg k _ h)

def positive (k : ℕ) := extend (clauses k) (fun _=>true)
theorem positive_ok (k : ℕ) : Checks (compile (clauses k)) (positive k) :=
  extend_ok _ _ ((eval_eq ..).trans rfl)

def target (k : ℕ) (v : Site (clauses k)) : ℤ := (positive k v).toNat+(positive k v).toNat
theorem target_split (k : ℕ) : Split (compile (clauses k)) (target k) :=
  ⟨positive k,positive k,positive_ok k,positive_ok k,fun _=>rfl⟩

end PhysicalPnp.BalancedCoverSource
