import PhysicalPnp.ClauseAffineFilter

/-! If the gathered equations admit all words, every permitted local row
has a global extension. The tables and the deterministic Gaussian candidate
are fixed under any number of further projection rounds. -/

namespace PhysicalPnp.ClauseAffineFixedPoint

open ClauseLocalAffine (Bits Block Satisfies equations candidate solve validates)
open ClauseAffineFilter (refineBlocks)
open GroundReadoutTernary (Table)
open ParityBasis (zero)

theorem table_eta (t : Table r) : Table.make r t.get=t := by
  induction t with
  | leaf b => rfl
  | split a b ha hb =>
    simpa [Table.make,Table.get,Fin.tail_cons] using congrArg₂ Table.split ha hb

def Unrestricted (bs : List (Block n)) := ∀x,Satisfies (equations bs) x

private theorem extension (B : Block n) (y : Bits B.address.length) : ∃x,B.localWord x=y := by
  classical
  exact ⟨Function.extend B.names y (fun _=>false),Function.extend_comp B.names.injective _ _⟩

theorem fixed (bs : List (Block n)) (all : Unrestricted bs) : refineBlocks bs=bs := by
  have same (B : Block n) : ClauseAffineFilter.keep B (ClauseAffineFilter.extendible (equations bs) B)=B := by
    have ext (y : Bits B.address.length) : ClauseAffineFilter.extendible (equations bs) B y=true := by
      obtain ⟨x,hx⟩ := extension B y
      exact (ClauseAffineFilter.extendible_iff ..).mpr ⟨x,all x,hx⟩
    simp only [ClauseAffineFilter.keep,ext,Bool.and_true,table_eta]
  simp [refineBlocks,ClauseAffineFilter.run_value,ClauseAffineFilter.screen,ClauseAffineFilter.mask,same]

theorem every_round (bs : List (Block n)) (all : Unrestricted bs) (k : ℕ) :
    (refineBlocks^[k]) bs=bs := Function.iterate_fixed (fixed bs all) k

private theorem recover_zero (p : ParityBasis.Plan n t) : p.recover (zero t)=zero n := by
  induction p with
  | done => funext i; simp [ParityBasis.Plan.recover,ParityBasis.Plan.recoverVector,zero]
  | check q ih => exact ih
  | pivot i s m q ih =>
    have res : ParityBasis.residual m (zero _)=zero _ := by
      funext j; simp [ParityBasis.residual,ParityBasis.twist_apply,Fin.tail,zero]
    rw [ParityBasis.Plan.recover_pivot,res,ih]
    funext j
    by_cases eq : j=i
    · subst j; simp [zero,ClauseWalsh.parity,ParityBasis.parity,Function.update_self]
    · simp [Function.update_of_ne eq,zero]

theorem candidate_at_zero (es : List (ClauseLocalAffine.Equation n)) (ok : Satisfies es (zero n)) :
    candidate es=some (zero n) := by
  have rhs : (ClauseLocalAffine.rhs es).get=zero _ := by
    rw [←(ClauseLocalAffine.equations_iff es (zero n)).mp ok]
    funext i; simp [ParityBasis.evalRows_apply,zero,ClauseWalsh.parity]
  rw [candidate,ClauseLocalAffine.findPlan_eq,rhs]
  simp [recover_zero]

theorem verdict (bs : List (Block n)) (all : Unrestricted bs) (k : ℕ) :
    solve ((refineBlocks^[k]) bs)=if validates bs (zero n) then some (zero n) else none := by
  rw [every_round bs all k]
  simp [solve,ClauseLocalAffine.run,candidate_at_zero _ (all (zero n))]

end PhysicalPnp.ClauseAffineFixedPoint
