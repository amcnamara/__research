import PhysicalPnp.TourSwitchClauseBoard
import PhysicalPnp.TourSwitchFlagWord

/-! Write a plain, loop-free, two-in/two-out adjacency file directly from
the project's original SAT encoding. The output length is bounded on all
binary words, including rejected syntax and arbitrarily spelled names. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Std.Sat TourSwitchFlagSync

def formulaWord (F : CNF (Fin n)) : Word :=
  let C:=wired (slots F) F
  ordinaryWord C.off C.on

theorem formulaWord_iff (F : CNF (Fin n)) :
    (TourSwitchRawBranch.solve (formulaWord F)).isSome=true ↔ ∃a,F.eval a=true :=
  (ordinaryWord_iff ..).trans (wired_iff F)

def graphFile (w : Word) : Word :=
  match SpectralRawFormula.parse w with
  | none => TourSwitchWord.encode TourSwitchRegularization.no.board
  | some p => formulaWord p.formula

theorem graphFile_regular (w : Word) : (TourSwitchWord.decode (graphFile w)).isSome=true := by
  cases parsed : SpectralRawFormula.parse w with
  | none =>
    apply (TourSwitchWord.decode_iff _).2
    rw [graphFile,parsed]
    exact ⟨_,TourSwitchWord.encode_length _,by simpa using TourSwitchRegularization.no_regular⟩
  | some p => rw [graphFile,parsed]; exact ordinaryWord_regular ..

theorem graphFile_eq (w : Word) :
    (TourSwitchRawBranch.solve (graphFile w)).isSome=HistoryCNF.binarySATLanguage w := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,SpectralRawFormula.parse_sat]
  cases parsed : SpectralRawFormula.parse w with
  | none =>
    rw [graphFile,parsed,TourSwitchRawBranch.solve_encode]
    simp
    exact fun _=>TourSwitchRegularization.no_tour
  | some p =>
    rw [graphFile,parsed,formulaWord_iff]
    simp

theorem graphFile_bits (w : Word) : (graphFile w).length≤64*(w.length+1)^6 := by
  cases parsed : SpectralRawFormula.parse w with
  | none =>
    rw [graphFile,parsed,TourSwitchWord.encode_length]
    change 25≤_
    have one : 1≤(w.length+1)^6 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  | some p =>
    rw [graphFile,parsed]
    apply (ordinaryWord_size ..).trans
    obtain ⟨names,sites,_⟩:=raw_sizes w p parsed
    have vertices := (wired_size (slots p.formula) p.formula).trans
      (Nat.mul_le_mul (show 2*p.names.length+2≤2*(w.length+1) by omega) sites)
    have upto : (wired (slots p.formula) p.formula).size≤8*(w.length+1)^3 := by
      apply vertices.trans
      calc 2*(w.length+1)*(2*(w.length+1)^2) = 4*(w.length+1)^3 := by ring
           _ ≤ _ := by omega
    have one : 1≤(w.length+1)^3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have padded := max_le (show 5≤8*(w.length+1)^3 by omega) upto
    exact (Nat.pow_le_pow_left padded 2).trans_eq (by ring)

/-- Erasing a flag before synchronization loses information on two unit clauses. -/
def twoUnits (sameSign : Bool) : CNF (Fin 1) := [[(0,true)],[(0,sameSign)]]


set_option maxRecDepth 4000 in
theorem erased_unit_edges :
    ∀ x y : Vertex 1 2 2,
      unionGraph (lower 2 (twoUnits true)) (upper 2 (twoUnits true)) x y =
      unionGraph (lower 2 (twoUnits false)) (upper 2 (twoUnits false)) x y := by decide +kernel

theorem shared_unit_yes : ∃a,(twoUnits true).eval a=true := ⟨fun _=>true,rfl⟩
theorem shared_unit_no : ¬∃a,(twoUnits false).eval a=true := by
  rintro ⟨a,h⟩
  cases x:a 0 <;> simp [twoUnits,CNF.eval,CNF.Clause.eval,x] at h

theorem wired_units_differ : formulaWord (twoUnits true)≠formulaWord (twoUnits false) := by
  intro same
  have yes := (formulaWord_iff _).2 shared_unit_yes
  rw [same,formulaWord_iff] at yes
  exact shared_unit_no yes

end PhysicalPnp.TourSwitchClauseRouter
