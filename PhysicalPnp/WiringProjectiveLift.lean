import PhysicalPnp.WiringProjective
import PhysicalPnp.SingleRailSAT

/-! Projective solutions survive compilation into one literal cyclic rail.
The data at a new site are a source projection, a complement, zero, or one.
The same construction supplies values for every numerical name in the file. -/
namespace PhysicalPnp.WiringProjective

open SharingCircle (Triple rot Order)
open WiringTripleRouting (integerLift rail copy)
open WiringSingleRail (installInt copies onName)
open WiringNinePhase (Affine)

variable {A : Type*} [Ring A] [StarRing A]

theorem routed_levels (F : List (Triple V)) (v : V→A) (h : ∀i,IsProjection (v i))
    (i : Fin (30*F.length)) : IsProjection (integerLift F v i) := by
  unfold integerLift Function.comp
  rcases (WiringTripleRouting.number F.length).symm i with ⟨o,c,t⟩|o
  · fin_cases t
    · exact h _
    · exact complement (h _)
    · exact zero
  · exact h _

theorem installed_levels (e : Order n) (v : Fin n→A) (h : ∀i,IsProjection (v i))
    (i : Fin (n*7)) : IsProjection (installInt e v i) := by
  obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv (m:=n) (n:=7)).surjective i
  change IsProjection (installInt e v (WiringSingleRail.port j k))
  rw [installInt]
  simp only [WiringSingleRail.parts_port]
  fin_cases k <;> first | exact zero | exact one | exact complement (h _) | exact h _

theorem printed_levels (e : Order n) (v : Fin n→A) (h : ∀i,IsProjection (v i))
    (j : ℕ) : IsProjection (onName e v j) := by
  unfold onName
  split
  next b =>
    obtain ⟨i,k⟩ := finProdFinEquiv.symm (⟨j,b⟩ : Fin (n*7*4))
    have here := installed_levels e v h i
    fin_cases k <;> first | exact here | exact complement here | exact zero
  next => exact zero

def solution [DecidableEq V] (F : List (Triple V)) (v : V→A) :=
  installInt (rail F) (integerLift F v)

theorem ring_model [DecidableEq V] (F : List (Triple V)) (v : V→A) (model : BoardModel F v) :
    (∀i,IsProjection (solution F v i)) ∧
    Affine A (rot _) (copies (rail F) (copy F)) (solution F v) :=
  ⟨installed_levels _ _ (routed_levels F v model.1),
    WiringSingleRail.affine _ _ _ (WiringTripleRouting.integerLift_rows F v model.2)⟩

theorem physical_file (w : Word) (v : ℕ→A) (model : BoardModel (WiringSATTriples.board w) v) :
    ∃ (x : ℕ→A) (F : Std.Sat.CNF ℕ),HistoryCNF.parse (SingleRailSAT.file w)=some F ∧
      WiringNinePhase.Raw.Sums F x ∧ ∀j,IsProjection (x j) := by
  let board := WiringSATTriples.board w
  let u := integerLift board v
  have solved := WiringTripleRouting.integerLift_rows board v model.2
  obtain ⟨F,parsed,valid⟩ := WiringSingleRail.raw_equations _ _ _ solved
  refine ⟨onName (rail board) u,F,?_,valid,printed_levels _ _ (routed_levels board v model.1)⟩
  rw [SingleRailSAT.file_eq]
  exact parsed

end PhysicalPnp.WiringProjective
