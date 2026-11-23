import PhysicalPnp.ClauseOverlapLadderShape
import PhysicalPnp.ClauseLocalBlocks

/-! The clause collector recovers affine relations from raw unordered scopes.
Several mounted groups may coincide on a scope without affecting closure. -/
namespace PhysicalPnp.ClauseOverlapLadder

open Std.Sat (CNF)
open ClauseLocalAffine (Closed xor3)
open ClauseLocalBlocks (scope fiber ByScopeAffine Narrow)

private theorem Rule.combine (r : Rule) (a b c u v w : Bool) :
    r.output ((a ^^ b) ^^ c) ((u ^^ v) ^^ w) =
      ((r.output a u ^^ r.output b v) ^^ r.output c w) := by
  cases r with
  | xorEdge rhs =>
    have all : ∀ d a b c u v w : Bool,
        next ((a ^^ b) ^^ c) ((u ^^ v) ^^ w) d =
        ((next a u d ^^ next b v d) ^^ next c w d) := by decide
    exact all ..
  | pin bit => cases bit <;> rfl

theorem Group.closed (g : Group n) : Closed (fun x=>g.emit.eval x) := by
  intro x y z hx hy hz
  rw [Group.emit_iff] at hx hy hz ⊢
  change x g.right = _ at hx
  change y g.right = _ at hy
  change z g.right = _ at hz
  change ((x g.right ^^ y g.right) ^^ z g.right) =
    g.rule.output ((x g.left ^^ y g.left) ^^ z g.left) ((x g.middle ^^ y g.middle) ^^ z g.middle)
  rw [hx,hy,hz,Rule.combine]

private theorem group_fiber (g : Group n) (s : Finset (Fin n)) :
    fiber g.emit s = if g.ports.toFinset=s then g.emit else [] := by
  by_cases hit : g.ports.toFinset=s <;>
    simp [fiber,Group.emit,scope,Group.map_row,hit]

theorem compile_by_scope (gs : List (Group n)) : ByScopeAffine (compile gs) := by
  induction gs with
  | nil => intro s x y z hx hy hz; rfl
  | cons g gs ih =>
    intro s x y z hx hy hz
    have app : fiber (compile (g::gs)) s=fiber g.emit s ++ fiber (compile gs) s := List.filter_append ..
    simp only [app,CNF.eval_append,Bool.and_eq_true] at hx hy hz ⊢
    refine ⟨?_,ih s x y z hx.2 hy.2 hz.2⟩
    by_cases hit : g.ports.toFinset=s
    · have id := (group_fiber g s).trans (if_pos hit)
      rw [id] at hx hy hz ⊢
      exact g.closed x y z hx.1 hy.1 hz.1
    · rw [group_fiber g s,if_neg hit]
      rfl

theorem by_scope_affine (a d : Word b) : ByScopeAffine (formula a d) := compile_by_scope (groups a d)

theorem narrow (a d : Word b) : Narrow (formula a d) :=
  ClauseLocalBlocks.width_three _ (fun _ mem=>(clause_shape a d mem).1.le)

theorem extracted_affine (a d : Word b) :
    ∀ B∈ClauseLocalBlocks.groups (formula a d), B.Affine :=
  ClauseLocalBlocks.groups_affine _ (by_scope_affine a d)

end PhysicalPnp.ClauseOverlapLadder
