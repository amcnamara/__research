import PhysicalPnp.ParityGuardRows
import PhysicalPnp.ClauseWalshTemplate
import PhysicalPnp.EqualityChainCut

/-! Every width-three CNF on n declared bits uses the same nonempty parity
supports and always prefers true. Its integer magnitudes and its public
constant carry the formula data. Only one extra data bit is installed. -/
namespace PhysicalPnp.ParityGuardFormula

open LocalReferenceSpin (Formula)
open ParityGuard (Cell)
open ClauseWalsh (parity character)
open ClauseWalshTemplate (slots coefficient)

/-- The constant coefficient is stored in the offset. -/
def directions (n : ℕ) := (slots n).filter (fun s=>s != ∅)
abbrev Index (n : ℕ) := Fin (directions n).length

def key (n : ℕ) (i : Index n) := (directions n).get i
def geometry (n : ℕ) := ParityGuard.support (key n)
def bound (F : Formula n) := 8*F.length
def coefficients (F : Formula n) (i : Index n) := coefficient F (key n i)
def magnitude (F : Formula n) := ParityGuard.magnitude (coefficients F) (bound F)
def offset (F : Formula n) := ParityGuard.publicOffset (coefficient F ∅) (coefficients F) (bound F)

def repair (F : Formula n) (v : Fin (n+1)→Bool) : ℕ :=
  ∑ e,if parity (geometry n e) v then 0 else magnitude F e

def value (F : Formula n) (v : Fin (n+1)→Bool) : ℤ := offset F+2*(repair F v:ℤ)

theorem direction_mem (s : Finset (Fin n)) : s∈directions n ↔ s.card≤3 ∧ s≠∅ := by
  simp [directions]

theorem key_spec (i : Index n) : (key n i).card≤3 ∧ key n i≠∅ :=
  (direction_mem _).mp (List.get_mem ..)

theorem keys_unique (n : ℕ) : Function.Injective (key n) := by
  intro i j h
  exact (List.Nodup.filter (fun s=>s != ∅) (ClauseWalshTemplate.slots_nodup n)).get_inj_iff.mp h

theorem directions_bound (n : ℕ) : (directions n).length≤(n+1)^3 :=
  (List.length_filter_le _ _).trans (ClauseWalshTemplate.slots_bound n)

private theorem directions_perm (n : ℕ) : (∅::directions n).Perm (slots n) := by
  apply (List.perm_ext_iff_of_nodup _ (ClauseWalshTemplate.slots_nodup n)).mpr
  · intro s
    by_cases h : s=∅ <;> simp [direction_mem,h]
  · simp [directions,(ClauseWalshTemplate.slots_nodup n).filter]

private theorem index_sum (xs : List A) (f : A→ℤ) : (∑i : Fin xs.length,f (xs.get i))=(xs.map f).sum := by
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map xs f)

theorem signed_exact (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (x : Fin n→Bool) :
    ParityGuard.source (coefficient F ∅) (coefficients F) (fun i=>parity (key n i) x)=
      8*(EqualityChainCut.violations F x:ℤ) := by
  let f (s : Finset (Fin n)) := coefficient F s*character s x
  rw [←ClauseWalshTemplate.sum_slots F narrow x]
  change coefficient F ∅+(∑i : Index n,f ((directions n).get i))=∑i : Fin (slots n).length,f ((slots n).get i)
  rw [index_sum,index_sum]
  simpa [f] using ((directions_perm n).map f).sum_eq

theorem bounded (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (i : Index n) :
    |coefficients F i|≤(bound F:ℤ) := by
  simpa [coefficients,bound] using ClauseWalshTemplate.coefficient_bound F narrow (key n i)

theorem representation (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (v : Fin (n+1)→Bool) :
    value F v=ParityGuard.energy (coefficient F ∅) (coefficients F) (bound F)
      (fun i=>parity (key n i) (Fin.tail v)) (v 0) := by
  rw [ParityGuard.repair_exact _ _ _ (bounded F narrow)]
  simp [value,offset,repair,geometry,ParityGuard.support_read,ParityGuard.repair,magnitude]

theorem active (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (x : Fin n→Bool) :
    value F (Fin.cons true x)=8*(EqualityChainCut.violations F x:ℤ) := by
  simpa only [representation F narrow,Fin.cons_zero,Fin.tail_cons,ParityGuard.active] using signed_exact F narrow x

theorem inactive (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (x : Fin n→Bool) :
    8*(EqualityChainCut.violations F x:ℤ)+2≤value F (Fin.cons false x) := by
  rw [representation F narrow,Fin.cons_zero,Fin.tail_cons,←signed_exact F narrow x]
  exact ParityGuard.inactive_gap ..

theorem zero_iff (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (v : Fin (n+1)→Bool) :
    value F v=0 ↔ v 0=true ∧ F.eval (Fin.tail v)=true := by
  have eta : Fin.cons (v 0) (Fin.tail v)=v := Fin.cons_self_tail v
  cases h : v 0
  · rw [h] at eta
    have gap := inactive F narrow (Fin.tail v)
    rw [eta] at gap
    have nonneg : (0:ℤ)≤(EqualityChainCut.violations F (Fin.tail v):ℤ) := by positivity
    simp only [Bool.false_eq_true,false_and,iff_false]; omega
  · rw [h] at eta
    have exactValue := active F narrow (Fin.tail v)
    rw [eta] at exactValue
    rw [exactValue,←EqualityChainCut.zero_violations]
    simp

def models (F : Formula n) (narrow : ∀ c∈F,c.length≤3) :
    {v : Fin (n+1)→Bool // value F v=0} ≃ ParsimoniousCNF.Models F where
  toFun v := ⟨Fin.tail v.1,((zero_iff F narrow v.1).mp v.2).2⟩
  invFun x := ⟨Fin.cons true x.1,(zero_iff F narrow _).mpr (by simpa using x.2)⟩
  left_inv v := by
    apply Subtype.ext
    change Fin.cons true (Fin.tail v.1)=v.1
    rw [←((zero_iff F narrow v.1).mp v.2).1,Fin.cons_self_tail]
  right_inv x := by
    apply Subtype.ext
    change Fin.tail (Fin.cons (α:=fun _ : Fin (n+1)=>Bool) true x.1)=x.1
    exact Fin.tail_cons ..

theorem geometry_budget (n : ℕ) : Fintype.card (Cell (Index n))≤2*(n+1)^3+1 ∧
    ∀e,(geometry n e).card≤4 := by
  refine ⟨?_,fun e=>ParityGuard.support_width _ 3 (fun i=>(key_spec i).1) e⟩
  rw [ParityGuard.cell_count,Fintype.card_fin]
  have h := directions_bound n
  omega

theorem magnitude_budget (F : Formula n) (narrow : ∀ c∈F,c.length≤3) :
    (∀e,0<magnitude F e) ∧ (∑e,magnitude F e)≤1+4*(n+1)^3*(8*F.length+1) := by
  refine ⟨ParityGuard.magnitude_pos _ _ (bounded F narrow),?_⟩
  apply (ParityGuard.total_magnitude _ _ (bounded F narrow)).trans
  simp only [Fintype.card_fin,bound]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (directions_bound n))) 1

end PhysicalPnp.ParityGuardFormula
