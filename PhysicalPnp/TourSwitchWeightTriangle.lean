import PhysicalPnp.TourSwitchWeightFactors
import PhysicalPnp.TourSwitchCutParityControl

/-! On the actual three-vertex triangle the two legal tours have the
distinct marks 1 and X. The formal witness survives, although setting
every mark to one makes these two contributions cancel. -/
namespace PhysicalPnp.TourSwitchWeights

open TourSwitchParse (Board Directory Represents)
open TourSwitchCutParity.Control (triangle word)
open MvPolynomial (X)

theorem every_tour_polynomial {B : Board v} (D : Directory B)
    (tours : ∀ use, (successor D use).IsCycleOn Set.univ) :
    polynomial D=∏ r : D.Root, (1+X r : MvPolynomial D.Root (ZMod 2)) := by
  classical
  unfold polynomial
  simp_rw [monomial_marking,flag_eq,if_pos (tours _),map_one,one_mul,marking]
  rw [←Fintype.prod_sum (fun (r : D.Root) (b : Bool)=>
    if b then (X r : MvPolynomial D.Root (ZMod 2)) else 1)]
  apply Finset.prod_congr rfl
  intro r _
  simp [Fintype.sum_bool,add_comm]

private theorem one_root {B : Board 3} (D : Directory B) (r : D.Root) : r=D.atRoot 0 := by
  have full := (TourSwitchThree.moves_iff B.switch).1 (decide_eq_true B.moves)
  exact (D.atRoot_self r).symm.trans (Subtype.ext ((D.same r 0).mp (full.2 (Set.mem_univ r.val) (Set.mem_univ 0))))

theorem triangle_polynomial {B : Board 3} (D : Directory B) (spec : Represents B triangle) :
    polynomial D=1+X (D.atRoot 0) := by
  have tours (use : D.Root→Bool) := TourSwitchCutParity.Control.every_cover_tours (successor D use)
    ((TourSwitchCutParity.Control.mem_legal _ _).mpr ((D.coverEquiv spec).symm use).property)
  have only : (Finset.univ : Finset D.Root)={D.atRoot 0} := by
    ext r
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    exact one_root D r
  rw [every_tour_polynomial D tours,only,Finset.prod_singleton]

theorem triangle_values {B : Board 3} (D : Directory B) (spec : Represents B triangle) :
    MvPolynomial.eval (fun _=>1) (polynomial D)=0 ∧ MvPolynomial.eval (fun _=>0) (polynomial D)=1 := by
  rw [triangle_polynomial D spec]
  simp [CharTwo.add_self_eq_zero]

theorem triangle_raw : ∃ B : Board 3, TourSwitchParse.parse 3 word=some B ∧
    polynomial B.directory=1+X (B.directory.atRoot 0) ∧
    MvPolynomial.eval (fun _=>1) (polynomial B.directory)=0 ∧
    MvPolynomial.eval (fun _=>0) (polynomial B.directory)=1 := by
  have parsed : (TourSwitchParse.parse 3 word).isSome=true := by
    apply (TourSwitchParse.parse_isSome 3 word).mpr
    simp only [TourSwitchCutParity.Control.word,TourSwitchWord.encode_length,TourSwitchWord.matrix_encode,true_and]
    exact TourSwitchRegularization.yes_regular
  obtain ⟨B,hit⟩ := Option.isSome_iff_exists.mp parsed
  have spec : Represents B triangle := by
    simpa only [TourSwitchCutParity.Control.word,TourSwitchWord.matrix_encode] using TourSwitchParse.parse_spec 3 word B hit
  exact ⟨B,hit,triangle_polynomial B.directory spec,triangle_values B.directory spec⟩

end PhysicalPnp.TourSwitchWeights
