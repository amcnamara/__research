import PhysicalPnp.IncidenceBagFormulaWide

/-! Expose an assignment to all data variables, or existentially hide them
while keeping the exact satisfied-clause mask. -/
namespace PhysicalPnp.IncidenceBag.Formula

open Std.Sat
open private no_private from PhysicalPnp.IncidenceBagFormulaWide

theorem rows_mem (F : CNF (Fin n)) (a : Bits n) :
    (a,nilBits) ∈ (Formula.rows n F).table ↔ F.eval a=true := by
  let fresh : Formula.Hidden (Formula.rows n F) → Fin n := fun i => (no_private F i).elim
  let w := Formula.witnessOf (Formula.rows n F) (a ∘ fresh)
  have unique (z : (Formula.rows n F).Witness) : w=z := by
    rw [←Formula.witness_bits _ z]
    exact congrArg (Formula.witnessOf _) (funext (fun i => (no_private F i).elim))
  have eq : F.eval a=((Formula.rows n F).evaluate a w).1 := by
    have e := congrArg Prod.fst (Formula.fragment_eval (Formula.rows n F) id fresh a)
    simpa [Formula.Fragment.read,Formula.rows_exact,w] using e
  rw [row_iff,eq]
  exact ⟨fun ⟨z,h⟩ => (unique z) ▸ congrArg Prod.fst h,
    fun yes => ⟨w,Prod.ext yes (Subsingleton.elim ..)⟩⟩

theorem closed_variables (t : Tree n c) (f : Bits c) :
    (nilBits,f) ∈ (Formula.closeVars n t).table ↔ ∃ a, (a,f) ∈ t.table := by
  induction n with
  | zero => exact ⟨fun h => ⟨nilBits,h⟩,fun ⟨a,h⟩ => (Subsingleton.elim a nilBits) ▸ h⟩
  | succ n ih =>
    rw [Formula.closeVars,ih]
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨⟨b,g⟩,mem,eq⟩ := Finset.mem_image.mp h
      cases eq
      exact ⟨b,mem⟩
    · rintro ⟨a,h⟩
      exact ⟨tailBits a,Finset.mem_image.mpr ⟨(a,f),h,rfl⟩⟩

end PhysicalPnp.IncidenceBag.Formula
