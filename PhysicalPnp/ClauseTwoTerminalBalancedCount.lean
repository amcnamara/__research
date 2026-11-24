import PhysicalPnp.ClauseTwoTerminalBalance
import PhysicalPnp.ClauseTwoTerminalMultiplicity
import PhysicalPnp.ClauseSpectralCompleteness

/-! The physical common-word count of a balanced file is an explicit power
of two times the number of models of its original CNF. -/
namespace PhysicalPnp.ClauseTwoTerminal.Balance

open LocalReferenceSpin (Formula literalCount)
open ClauseSpectralCompleteness (modelCount)
open scoped BigOperators

def scale (F : Formula n) : ℕ := 2*2^(F.flatten.length-F.length)

theorem uniform (F : Formula n) :
    Nat.card {zs : List Pins.Row // Pins.Common (publish (pad F)) zs}=scale F*modelCount F := by
  rw [Multiplicity.common_count]
  simp only [eval,true_count,clause_count]
  have e : 2*F.flatten.length-(F.length+F.flatten.length)=F.flatten.length-F.length := by omega
  rw [e]
  let p:=2^(F.flatten.length-F.length)
  change 2*(∑a : Fin n→Bool,if F.eval a=true then p else 0)=2*p*_
  rw [←Finset.sum_filter]
  simp [modelCount,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem dimensions (F : Formula n) :
    (publish (pad F)).switches.length=n+1+4*F.flatten.length ∧
    (publish (pad F)).width=n+F.length+5*F.flatten.length+2 := by
  have geom:=geometry (pad F)
  have wire:=congrArg List.length (published_board (pad F))
  simp only [Public.board,List.length_map] at wire
  have occ : literalCount (pad F)=4*F.flatten.length := (flat_size _).symm.trans (occurrence_count F)
  have c:=clause_count F
  exact ⟨by omega,by change Size _ _ _=_; omega⟩

theorem file_size (w : Word) : (translate w).length≤16*(w.length+1)^2 := by
  cases parsed : SpectralRawFormula.parse w with
  | none=>simp [translate,parsed]
  | some p=>
    let P:=publish (pad p.formula)
    have sides:=dimensions p.formula
    have room:=SpectralRawFormula.parse_budget w p parsed
    have fs:=flat_size p.formula
    unfold literalCount at fs
    have switchCount : P.switches.length≤2*w.length := by change (publish _).switches.length≤_; omega
    have width : P.width≤2*w.length := by change (publish _).width≤_; omega
    have cap : 3*P.width+2+(4*P.width+1)*P.switches.length≤
        3*(2*w.length)+2+(4*(2*w.length)+1)*(2*w.length) := by gcongr
    simpa only [translate,parsed,panelFile] using (Codec.size P).trans (cap.trans (by nlinarith))

theorem raw_count (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p) :
    ∃P, Codec.parse (translate w)=some P ∧
      Nat.card {zs : List Pins.Row // Pins.Common P zs}=scale p.formula*modelCount p.formula :=
  ⟨publish (pad p.formula),by simp [translate,parsed,panelFile,Codec.roundtrip],uniform p.formula⟩

end PhysicalPnp.ClauseTwoTerminal.Balance
