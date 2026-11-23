import PhysicalPnp.GroundReadoutTernary
import PhysicalPnp.ClauseWalshBounds
import PhysicalPnp.Transmission

/-! Emit ordinary clauses of width at most three from the existing local
verifier tests. Each rejecting row contributes the single clause forbidding
that row. The resulting system preserves the original model count. -/

namespace PhysicalPnp.ClauseParityTernary

open Std.Sat (CNF)
open LocalReferenceSpin (Formula Factor Spin cap)
open GroundReadoutTernary (Record program)
open PlanarVerifierReadout (spinIndex factorIndex)

def deny (names : List V) (number : V→Fin n) (y : Fin names.length→Bool) : CNF.Clause (Fin n) :=
  List.ofFn fun i=>(number (names.get i),!y i)

theorem deny_iff (names : List V) (number : V→Fin n) (y : Fin names.length→Bool) (x : Fin n→Bool) :
    (deny names number y).eval x=true ↔ (fun i=>x (number (names.get i)))≠y := by
  simp only [deny,CNF.Clause.eval,List.any_eq_true,List.mem_ofFn]
  constructor
  · rintro ⟨p,⟨i,rfl⟩,h⟩ eq
    have hi := congrFun eq i
    change x (number (names.get i))=y i at hi
    change (x (number (names.get i)) == !y i)=true at h
    rw [hi] at h
    cases v : y i <;> simp [v] at h
  · intro h
    obtain ⟨i,ne⟩ := Function.ne_iff.mp h
    refine ⟨_,⟨i,rfl⟩,?_⟩
    change (x (number (names.get i)) == !y i)=true
    change x (number (names.get i))≠y i at ne
    cases h₁ : x (number (names.get i)) <;> cases h₂ : y i <;> simp_all

def words (m : ℕ) := List.ofFn (Transmission.wordIndex m).symm

@[simp] theorem mem_words (x : Fin m→Bool) : x∈words m :=
  List.mem_ofFn.mpr ⟨Transmission.wordIndex m x,Equiv.symm_apply_apply ..⟩

def emit (number : V→Fin n) (r : Record V) : Formula n :=
  ((words r.address.length).filter fun y=>!r.table.get y).map (deny r.address number)

theorem emit_iff (number : V→Fin n) (r : Record V) (x : Fin n→Bool) :
    (emit number r).eval x=true ↔ r.read (x ∘ number)=true := by
  let observed (i : Fin r.address.length) := x (number (r.address.get i))
  change _ ↔ r.table.get observed=true
  simp only [emit,CNF.eval,List.all_eq_true,List.mem_map,List.mem_filter,mem_words,true_and,
    Bool.not_eq_true',forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,deny_iff]
  constructor
  · intro all
    by_contra! reject
    exact (all observed (Bool.eq_false_iff.mpr reject)) rfl
  · intro pass y reject
    change observed≠y
    rintro rfl
    simp_all

def checks (F : Formula d) : List (Option (Factor F)) :=
  none::List.ofFn (fun i=>some ((factorIndex F).symm i))

@[simp] theorem mem_checks (F : Formula d) (p : Option (Factor F)) : p∈checks F := by
  cases p with
  | none => simp [checks]
  | some f => exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨factorIndex F f,by simp⟩)

def compile (F : Formula d) : Formula (Fintype.card (Spin F)) :=
  (checks F).flatMap (fun p=>emit (spinIndex F) (program F p))

theorem compile_iff (F : Formula d) (x : Fin (Fintype.card (Spin F))→Bool) :
    (compile F).eval x=true ↔ GroundReadoutTernary.Pass F (x ∘ spinIndex F) := by
  simp only [GroundReadoutTernary.Pass,GroundReadoutTernary.flat,true_and]
  change ((checks F).flatMap (fun p=>emit (spinIndex F) (program F p))).all _=true ↔ _
  simp only [List.all_flatMap,List.all_eq_true,mem_checks,true_implies]
  apply forall_congr'
  intro p
  simpa only [CNF.eval,List.all_eq_true] using emit_iff (spinIndex F) (program F p) x

def models (F : Formula d) : ParsimoniousCNF.Models (compile F) ≃ ParsimoniousCNF.Models F :=
  (Equiv.subtypeEquiv ((spinIndex F).symm.arrowCongr (Equiv.refl Bool))
    (fun x=>compile_iff F x)).trans (GroundReadoutTernary.models F)

theorem width_three (F : Formula d) (c : CNF.Clause (Fin (Fintype.card (Spin F)))) (hc : c∈compile F) :
    c.length≤3 := by
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hc
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
  simpa [deny] using (program F p).small

theorem emit_size (number : V→Fin n) (r : Record V) : (emit number r).length≤8 := by
  simp only [emit,List.length_map]
  have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) r.small
  exact (List.length_filter_le ..).trans (by simpa [words] using h)

theorem clause_count (F : Formula d) : (compile F).length≤8*(cap F+1) := by
  have bound (ps : List (Option (Factor F))) :
      (ps.flatMap (fun p=>emit (spinIndex F) (program F p))).length≤8*ps.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have h := emit_size (spinIndex F) (program F p)
      omega
  simpa [compile,checks] using bound (checks F)

theorem record_count (F : Formula d) : (ClauseWalsh.table (compile F)).length≤64*(cap F+1) := by
  have h := (ClauseWalsh.width_three _ (width_three F)).2.2.1
  exact h.trans (by simpa [←Nat.mul_assoc] using Nat.mul_le_mul_left 8 (clause_count F))

end PhysicalPnp.ClauseParityTernary
