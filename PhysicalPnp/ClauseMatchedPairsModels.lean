import PhysicalPnp.ClauseMatchedPairs

/-! Exact reconstruction of the prefix registers and all four private
sensor ports from their data assignment. The bijection also covers a
formula with empty clauses or unused input names. -/
namespace PhysicalPnp.ClauseMatchedPairs

open Std.Sat
open LocalReferenceSpin (Formula Occ ClauseId literal)
open private partialOr or_next formula_all from PhysicalPnp.LocalReferenceSpin

def extend (F : Formula n) (x : Fin n→Bool) : Site F→Bool
  | .inl i => x i
  | .inr (.inl ⟨c,j⟩) => partialOr F x c j.val
  | .inr (.inr ((g,k),d)) =>
    tapValue (partialOr F x g.1 g.2.val) (litValue F x g) (partialOr F x g.1 (g.2.val+1)) k d

@[simp] theorem project_extend (F : Formula n) (x : Fin n→Bool) : project F (extend F x)=x := rfl

theorem extend_accepts (F : Formula n) (x : Fin n→Bool) (sat : F.eval x=true) :
    (compile F).Accepts (extend F x) := by
  apply (signals_iff ..).mpr
  refine ⟨fun _=>rfl,?_,fun _ _ _=>rfl,?_⟩
  · intro c
    simpa [finish,acc,extend,partialOr,CNF.Clause.eval] using (formula_all F x).mp sat c
  · rintro ⟨c,k⟩; exact or_next F x c k

theorem reconstruct (F : Formula n) (y : Site F→Bool) (ok : (compile F).Accepts y) :
    F.eval (project F y)=true ∧ y=extend F (project F y) := by
  have sigs := (signals_iff ..).mp ok
  have accum (c : ClauseId F) (j : Fin (F[c].length+1)) :
      y (acc F c j)=partialOr F (project F y) c j.val := by
    induction j using Fin.induction with
    | zero=>exact sigs.beginRow c
    | succ i ih=>
      change y (acc F c i.succ)=partialOr F (project F y) c (i.val+1)
      rw [or_next,←show y (acc F c i.castSucc)=partialOr F (project F y) c i.val from ih]
      exact sigs.step ⟨c,i⟩
  constructor
  · apply (formula_all ..).mpr; intro c
    have last:=(accum c (Fin.last _)).symm.trans (sigs.endRow c)
    simpa [partialOr,CNF.Clause.eval] using last
  · funext v
    rcases v with i | (⟨c,j⟩ | ⟨⟨g,k⟩,d⟩)
    · rfl
    · exact accum c j
    · exact (sigs.wired g k d).trans (by
        rw [show y (prev F g)=_ from accum g.1 g.2.castSucc,show y (next F g)=_ from accum g.1 g.2.succ]
        rfl)

/-- Each valid data assignment supplies *all* accepting bits of the board.
Pointwise equality, even on unused names, is retained by the projection. -/
theorem accepts_iff (F : Formula n) (y : Site F→Bool) :
    (compile F).Accepts y ↔ F.eval (project F y)=true ∧ y=extend F (project F y) := by
  refine ⟨reconstruct F y,?_⟩
  rintro ⟨sat,canon⟩
  exact canon ▸ extend_accepts F _ sat

abbrev Solutions (F : Formula n) := {y : Site F→Bool // (compile F).check y=true}

def modelsEquiv (F : Formula n) : Solutions F ≃ ParsimoniousCNF.Models F where
  toFun y := ⟨project F y.val,(reconstruct F y.val ((Board.check_iff ..).mp y.property)).1⟩
  invFun x := ⟨extend F x.val,(Board.check_iff ..).mpr (extend_accepts F x.val x.property)⟩
  left_inv y := Subtype.ext (reconstruct F y.val ((Board.check_iff ..).mp y.property)).2.symm
  right_inv _ := rfl

theorem count (F : Formula n) : Nat.card (Solutions F)=Fintype.card (ParsimoniousCNF.Models F) :=
  (Nat.card_congr (modelsEquiv F)).trans Nat.card_eq_fintype_card

theorem feasible (F : Formula n) : (∃y,(compile F).check y=true) ↔ ∃x,F.eval x=true :=
  ⟨fun ⟨y,h⟩=>⟨_,(reconstruct F y ((Board.check_iff ..).mp h)).1⟩,
   fun ⟨x,h⟩=>⟨_,(Board.check_iff ..).mpr (extend_accepts F x h)⟩⟩

/-- The raw parser merges alternate binary spellings of the same name.
A word for which parsing fails has no compiled witness. -/
theorem raw_iff (w : Word) : HistoryCNF.BinarySAT w ↔
    ∃ p,SpectralRawFormula.parse w=some p ∧ ∃ y,(compile p.formula).check y=true := by
  simp only [SpectralRawFormula.parse_sat,feasible]

end PhysicalPnp.ClauseMatchedPairs
