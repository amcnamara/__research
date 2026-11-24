import PhysicalPnp.TourSwitchWeightPairedRoots
import Mathlib.Algebra.MvPolynomial.Rename

/-! Read the actual directory polynomial in physical (layer,block)
coordinates. Every base gives three of the four possible local monomials.
The base chosen by the parser can be read from its own outgoing edges. -/
namespace PhysicalPnp.TourSwitchWeights.Paired

open TourSwitchParse (Board Directory Represents)
open TourSwitchPaired (Vertex)
open TourSwitchLaneIndex (Block)
open MvPolynomial (X C rename)

theorem factor_choices {R : Type*} [CommSemiring R] (x y : R) :
    factor false false x y=1+x+y ∧ factor true false x y=x+1+x*y ∧
    factor false true x y=y+x*y+1 ∧ factor true true x y=x*y+y+x := by
  simp [factor,value]

private theorem rename_marking {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι≃κ) (u : κ→Bool) :
    rename e (marking (u ∘ e))=marking u := by
  classical
  simp only [marking,map_prod,Function.comp_apply]
  calc
    _ = ∏ i : ι, (if u (e i) then (X (e i) : MvPolynomial κ (ZMod 2)) else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : u (e i)=true <;> simp [h]
    _ = _ := e.prod_comp (fun k=>if u k then X k else 1)

theorem relative_tour {B : Board n} (D : Directory B) (e : Fin n≃Vertex m)
    (spec : Represents B (TourSwitchPaired.matrix e)) (u : Key m→Bool) :
    (TourSwitchWeights.successor D (u ∘ naming D e spec)).IsCycleOn Set.univ ↔ Allowed (setting e B.base) u := by
  rw [successor_relative D e spec u,placed,TourSwitchPaired.successor_cycle]
  rfl

theorem renamed_table {B : Board n} (D : Directory B) (e : Fin n≃Vertex m)
    (spec : Represents B (TourSwitchPaired.matrix e)) :
    rename (naming D e spec) (polynomial D)=table (setting e B.base) X := by
  classical
  let names := naming D e spec
  let pull : (Key m→Bool) ≃ (D.Root→Bool) := names.symm.arrowCongr (Equiv.refl Bool)
  let term (s : D.Root→Bool) := rename names (MvPolynomial.monomial (exponent s) (flag (TourSwitchWeights.successor D s)))
  rw [polynomial,map_sum]
  calc
    _ = ∑ u : Key m→Bool, term (u ∘ names) := (pull.sum_comp term).symm
    _ = _ := by
      unfold table
      apply Finset.sum_congr rfl
      intro u _
      simp only [term,monomial_marking,map_mul,MvPolynomial.rename_C,rename_marking,flag_eq]
      change C (if (TourSwitchWeights.successor D (u ∘ naming D e spec)).IsCycleOn Set.univ then 1 else 0)*
          marking u=_
      simp only [relative_tour]
      by_cases ok : Allowed (setting e B.base) u <;> simp [ok,marking,value]

theorem represented_product {B : Board n} (D : Directory B) (e : Fin n≃Vertex m)
    (spec : Represents B (TourSwitchPaired.matrix e)) :
    rename (naming D e spec) (polynomial D) = ∏ i : Block m,
      factor (setting e B.base (0,i)) (setting e B.base (1,i)) (X (0,i)) (X (1,i)) :=
  (renamed_table D e spec).trans (table_product _ _)

theorem straight_base (e : Fin n≃Vertex m) : setting e (TourSwitchPaired.board e).base=fun _=>false := by
  have perm : e.permCongr (TourSwitchPaired.board e).base=TourSwitchPaired.straight m := by
    apply Equiv.ext
    intro i
    change e (e.symm (TourSwitchPaired.straight m (e (e.symm i))))=TourSwitchPaired.straight m i
    simp
  funext ⟨l,i⟩
  rw [setting,perm]
  fin_cases l <;> simp [TourSwitchPaired.flags,TourSwitchPaired.flag,TourSwitchPaired.choice]

theorem canonical_product (e : Fin n≃Vertex m) (D : Directory (TourSwitchPaired.board e)) :
    rename (naming D e (TourSwitchPaired.represents e)) (polynomial D) =
      ∏ i : Block m, (1+X (0,i)+X (1,i) : MvPolynomial (Key m) (ZMod 2)) := by
  rw [represented_product,straight_base]
  simp only [factor_false]

/-- For the original row-major file, use the returned matching to read the
two orientations at each bit. The public naming is a proved equivalence. -/
theorem parsed_product (m : ℕ) {B : Board (TourSwitchPaired.Size m)}
    (parsed : TourSwitchParse.parse (TourSwitchPaired.Size m) (TourSwitchPaired.word m)=some B) :
    ∃ names : B.directory.Root≃Key m, rename names (polynomial B.directory) =
      ∏ i : Block m, factor (setting (TourSwitchPaired.number m).symm B.base (0,i))
        (setting (TourSwitchPaired.number m).symm B.base (1,i)) (X (0,i)) (X (1,i)) := by
  let e := (TourSwitchPaired.number m).symm
  have spec : Represents B (TourSwitchPaired.matrix e) := by
    simpa only [TourSwitchPaired.word,TourSwitchWord.matrix_encode,e] using TourSwitchParse.parse_spec _ _ B parsed
  exact ⟨naming B.directory e spec,represented_product B.directory e spec⟩

theorem raw_product (m : ℕ) : ∃ B : Board (TourSwitchPaired.Size m),
    TourSwitchParse.parse (TourSwitchPaired.Size m) (TourSwitchPaired.word m)=some B ∧
    ∃ names : B.directory.Root≃Key m, rename names (polynomial B.directory) =
      ∏ i : Block m, factor (setting (TourSwitchPaired.number m).symm B.base (0,i))
        (setting (TourSwitchPaired.number m).symm B.base (1,i)) (X (0,i)) (X (1,i)) := by
  have valid := (TourSwitchParse.parse_isSome (TourSwitchPaired.Size m) (TourSwitchPaired.word m)).mpr
    (show _ ∧ _ from ⟨TourSwitchWord.encode_length _,by
      rw [TourSwitchPaired.word,TourSwitchWord.matrix_encode]
      exact TourSwitchPaired.regular _⟩)
  obtain ⟨B,hit⟩ := Option.isSome_iff_exists.mp valid
  exact ⟨B,hit,parsed_product m hit⟩

end PhysicalPnp.TourSwitchWeights.Paired
