import PhysicalPnp.ClauseAffineFilterWork
import PhysicalPnp.ClauseLocalAffine

/-! One round of feasibility tests against the shared relaxation can remove
rows from a nonlinear local constraint. Every original satisfying assignment
survives. Recompute the equations on the smaller tables and check one word. -/

namespace PhysicalPnp.ClauseAffineFilter

open ClauseLocalAffine (Bits Block Pass Closed Satisfies equations xor3)

def refineBlocks (bs : List (Block n)) := (run (equations bs) bs).value

theorem refined_pass (bs : List (Block n)) (x : Bits n) : Pass (refineBlocks bs) x ↔ Pass bs x := by
  rw [refineBlocks,run_value]
  exact preserves bs _ (ClauseLocalAffine.necessary bs) x

@[simp] theorem refined_length (bs : List (Block n)) : (refineBlocks bs).length=bs.length := by
  simp [refineBlocks,run_value,screen,mask]

private theorem projected_closed (es : List (ClauseLocalAffine.Equation n)) (B : Block n) :
    Closed (extendible es B) := by
  intro a b c ha hb hc
  obtain ⟨x,hx,rfl⟩ := (extendible_iff es B a).mp ha
  obtain ⟨y,hy,rfl⟩ := (extendible_iff es B b).mp hb
  obtain ⟨z,hz,rfl⟩ := (extendible_iff es B c).mp hc
  refine (extendible_iff ..).mpr ⟨xor3 x y z,?_,rfl⟩
  rintro ⟨s,v⟩ mem
  have xa := hx (s,v) mem
  have ya := hy (s,v) mem
  have za := hz (s,v) mem
  change ClauseWalsh.parity s x=v at xa
  change ClauseWalsh.parity s y=v at ya
  change ClauseWalsh.parity s z=v at za
  change ClauseWalsh.parity s (xor3 x y z)=v
  rw [ClauseLocalAffine.parity_xor3,xa,ya,za]
  cases v <;> rfl

theorem still_affine (bs : List (Block n)) (affine : ∀B∈bs,B.Affine) :
    ∀B∈refineBlocks bs,B.Affine := by
  intro B mem
  simp only [refineBlocks,run_value,screen,mask,List.mem_map] at mem
  obtain ⟨A,a,rfl⟩ := mem
  intro x y z hx hy hz
  simp only [keep,GroundReadoutTernary.Table.get_make,Bool.and_eq_true] at hx hy hz ⊢
  exact ⟨affine A a x y z hx.1 hy.1 hz.1,projected_closed _ A x y z hx.2 hy.2 hz.2⟩

def solve (bs : List (Block n)) := ClauseLocalAffine.solve (refineBlocks bs)

theorem sound (bs : List (Block n)) (x : Bits n) (found : solve bs=some x) : Pass bs x :=
  (refined_pass bs x).mp (ClauseLocalAffine.sound _ _ found)

theorem complete (bs : List (Block n)) (affine : ∀B∈refineBlocks bs,B.Affine)
    (x : Bits n) (pass : Pass bs x) : ∃y,solve bs=some y :=
  ClauseLocalAffine.complete_affine _ affine x ((refined_pass bs x).mpr pass)

theorem refined_work (bs : List (Block n)) :
    (run (equations bs) bs).work≤1+bs.length*(perBlock n (8*bs.length)+1) := by
  apply (run_work ..).trans
  have t := ClauseLocalAffine.row_budget bs
  unfold perBlock probeBudget
  gcongr

end PhysicalPnp.ClauseAffineFilter
