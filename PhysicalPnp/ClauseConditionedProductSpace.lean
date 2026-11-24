import PhysicalPnp.ClauseConditionedMatched

/-! The affine candidate space and residual list actually extracted from the
growing parity controls, before taking any conditional measurements. -/
namespace PhysicalPnp.ClauseConditioned.Matched

open Std.Sat (CNF)
open ClauseLocalAffine (Bits Satisfies Closed xor3)
open ClauseLocalBlocks (scope fiber Narrow ByScopeAffine)
open ClauseFrontierAffine (constraints residual)
open Family (names data guard wide guards)
open private row from PhysicalPnp.ClauseConditionedMatched
open private wide_groups from PhysicalPnp.ClauseHunterCalibration

abbrev Vertex (b : ℕ) := Fin (b*3+3)
def port (i : Fin b) (j : Fin 3) : Vertex b := data (names _) (site i j)
def gate (i : Fin b) (s : Bool) : CNF (Vertex b) := (parity s).relabel (port i)
def core (odd : Bits b) : CNF (Vertex b) :=
  (List.finRange b).flatMap (fun i=>gate i (odd i)) ++ guards (names _)
def tail (want : Bits (b*3)) : CNF (Vertex b) :=
  (List.finRange (b*3)).map (fun i=>wide (names _) i (want i))

theorem split (odd : Bits b) (want : Bits (b*3)) :
    Family.formula (names _) (product odd) want=core odd++tail want := by
  simp [Family.formula,product,core,tail,gate,port,CNF.relabel,CNF.Clause.relabel,
    List.map_flatMap,List.map_map,Function.comp_def]
  rfl

private theorem scoped_append (F G : CNF (Fin n)) (h : ByScopeAffine F) (j : ByScopeAffine G) :
    ByScopeAffine (F++G) := by
  intro s x y z hx hy hz
  have eq : fiber (F++G) s=fiber F s++fiber G s := List.filter_append ..
  simp only [eq,CNF.eval_append,Bool.and_eq_true] at hx hy hz ⊢
  exact ⟨h s x y z hx.1 hy.1 hz.1,j s x y z hx.2 hy.2 hz.2⟩

private theorem scoped_flat {α} (l : List α) (f : α→CNF (Fin n)) (good : ∀a,ByScopeAffine (f a)) :
    ByScopeAffine (l.flatMap f) := by
  induction l with
  | nil => intro s x y z hx hy hz; rfl
  | cons a l ih => exact scoped_append _ _ (good a) ih

private theorem one_scope (F : CNF (Fin n)) (s : Finset (Fin n)) (one : ∀c∈F,scope c=s)
    (closed : Closed (fun x=>F.eval x)) : ByScopeAffine F := by
  intro t
  by_cases eq : s=t
  · have same : fiber F t=F := List.filter_eq_self.mpr (fun c hc=>decide_eq_true ((one _ hc).trans eq))
    rw [same]
    exact closed
  · have empty : fiber F t=[] := List.filter_eq_nil_iff.mpr (fun c hc hit=>eq ((one _ hc).symm.trans (of_decide_eq_true hit)))
    rw [empty]
    intro x y z hx hy hz
    rfl

private theorem gate_affine (i : Fin b) (v : Bool) : ByScopeAffine (gate i v) := by
  apply one_scope _ {port i 0,port i 1,port i 2}
  · intro c hc
    simp only [gate,parity,CNF.relabel,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> simp [row,scope,CNF.Clause.relabel]
  · intro x y z hx hy hz
    have combine : ∀ a b c d e f g h k : Bool,
        ((a ^^ b ^^ c) ^^ (d ^^ e ^^ f) ^^ (g ^^ h ^^ k)) =
          ((a ^^ d ^^ g) ^^ (b ^^ e ^^ h) ^^ (c ^^ f ^^ k)) := by decide +kernel
    simp only [gate,CNF.eval_relabel,parity_eval,Function.comp_apply,xor3] at hx hy hz ⊢
    rw [combine,hx,hy,hz]
    cases v <;> rfl

private theorem core_affine (odd : Bits b) : ByScopeAffine (core odd) := by
  apply scoped_append _ _ (scoped_flat _ _ (fun i=>gate_affine i (odd i)))
  change ByScopeAffine ((List.finRange 3).map (fun j=>[(guard (names (b*3)) j,false)]))
  change ByScopeAffine ((List.finRange 3).flatMap (fun j => [[(Family.guard (names (b*3)) j,false)]]))
  apply scoped_flat
  intro j
  apply one_scope _ {guard (names (b*3)) j}
  · simp [scope]
  · intro x y z hx hy hz
    simp only [CNF.eval,CNF.Clause.eval,List.all_cons,List.all_nil,List.any_cons,List.any_nil,
      Bool.or_false,Bool.and_true,beq_iff_eq] at hx hy hz ⊢
    simp [xor3,hx,hy,hz]

private theorem core_narrow (odd : Bits b) : Narrow (core odd) := by
  apply ClauseLocalBlocks.width_three
  intro c hc
  obtain hc|hc := List.mem_append.mp hc
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hc
    simp only [gate,parity,CNF.relabel,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> exact (by decide : 3≤3)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    exact (by decide : 1≤3)

private theorem tail_wide (want : Bits (b*3)) : ∀c∈tail want,3<(scope c).card := by
  rintro c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  simp [scope,wide,data,Family.guard]

theorem extracted_rows (odd : Bits b) (want : Bits (b*3)) :
    residual (Family.formula (names _) (product odd) want)=tail want := by
  rw [split]
  exact ClauseFrontierAffine.residual_append _ _ (core_narrow odd) (core_affine odd) (tail_wide want)

theorem candidate (odd : Bits b) (want : Bits (b*3)) (x : Bits (b*3+3)) :
    Satisfies (constraints (Family.formula (names _) (product odd) want)) x ↔
      (∀i,(x (port i 0) ^^ x (port i 1) ^^ x (port i 2))=odd i) ∧
      ∀j,x (guard (names _) j)=false := by
  rw [split]
  have eq : Satisfies (constraints (core odd++tail want)) x ↔ Satisfies (constraints (core odd)) x := by
    simp only [constraints,ClauseLocalAffine.system_iff,wide_groups _ _ (tail_wide want)]
  rw [eq]
  have yes := (ClauseLocalAffine.affine_exact _ (ClauseLocalBlocks.groups_affine _ (core_affine odd)) x).trans
    (ClauseLocalBlocks.exact _ (core_narrow odd) x)
  rw [show Satisfies (constraints (core odd)) x ↔ (core odd).eval x=true from yes]
  have rows : CNF.eval x ((List.finRange b).flatMap (fun i=>gate i (odd i)))=true ↔
      ∀i : Fin b,(gate i (odd i)).eval x=true := by
    simp [CNF.eval,List.all_flatMap]
  have dummies : (guards (names (b*3))).eval x=true ↔ ∀j,x (Family.guard (names _) j)=false := by
    simp [guards,CNF.eval,CNF.Clause.eval,List.all_map]
  rw [core,CNF.eval_append,Bool.and_eq_true,rows,dummies]
  apply and_congr_left
  intro _
  simp only [gate,CNF.eval_relabel,parity_eval,Function.comp_apply]

end PhysicalPnp.ClauseConditioned.Matched
