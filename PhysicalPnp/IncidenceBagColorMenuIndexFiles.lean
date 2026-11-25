import PhysicalPnp.IncidenceBagColorSATMenuIndex
import PhysicalPnp.IncidenceBagColorMenuQuantumIndex
import PhysicalPnp.IncidenceBagColorMenuQuantumPair
import PhysicalPnp.IncidenceBagColorMenuArea

/-! Exact and bounded-error physical memory for a late yes/no SAT request.
Preparation receives the actual initial file prefix and relinquishes it.
Only the query suffix is supplied later. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.IndexFiles
open QuantumSearchMixedAdvice (Density)
open FixedSearchFingerprint (Effect mixedProbability)
open TourSwitchLaneQuantum (other)
open private complement_mixed from PhysicalPnp.TourSwitchLaneQuantum

noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

def recover (k : ℕ) (pre : Word) : Bits k := fun i=>
  let x:=pre++[false]
  SAT.Native.Witness.valuation x (Menu.Native.mask x) i.val

@[simp] theorem recovered (s : Bits k) : recover k (Index.stored s)=s := by
  funext i
  simp [recover,Index.stored_file,Menu.Native.decoded]

private theorem yesBit (x : Bool) : (x==true)=x := by cases x <;> rfl

def FileExact (k : ℕ) (send : Word→Density J) (query : Fin k→Bool→Effect J) :=
  ∀(s : Bits k) (i : Fin k) (b : Bool),mixedProbability (query i b) (send (Index.stored s))=
    if HistoryCNF.binarySATLanguage (Index.stored s++Index.request i b) then 1 else 0

theorem dimension (k : ℕ) :
    (∃(send : Word→Density J) (query : Fin k→Bool→Effect J),FileExact k send query) ↔
      2^k≤Fintype.card J := by
  rw [←QuantumIndex.mixed_iff]
  constructor
  · rintro ⟨send,query,ok⟩
    exact ⟨fun s=>send (Index.stored s),fun i=>query i true,fun s i=>by
      simpa only [←Index.split,Index.binary_value,yesBit] using ok s i true⟩
  · rintro ⟨send,query,ok⟩
    refine ⟨fun pre=>send (recover k pre),fun i b=>if b then query i else other (query i),?_⟩
    intro s i b
    simp only [←Index.split,Index.binary_value,recovered]
    cases b <;> simp [complement_mixed,ok s i]
    cases s i <;> norm_num

theorem certain_area (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (R : Finset AreaSimulation.Point)
    (hp : 0<planck) (hc : planck*Real.log (Fintype.card S) ≤ faceArea)
    (send : Word→Density (Quantum.Area.Basis S R)) (read : Fin k→Bool→Effect (Quantum.Area.Basis S R))
    (ok : FileExact k send read) : (k:ℝ)*Real.log 2 ≤ Quantum.Area.entropy R planck faceArea := by
  have enough:=(dimension k).mp ⟨send,read,ok⟩
  have lower : (2:ℝ)^k≤(AreaSimulation.records S R).card := by
    exact_mod_cast (show 2^k≤(AreaSimulation.records S R).card by simpa [Quantum.Area.Basis] using enough)
  have lift:=Real.log_le_log (by positivity) lower
  rw [Real.log_pow] at lift
  exact lift.trans (AreaSimulation.records_area S R hp hc)

def rawScore (write : Word→Bool) (read : Bool→Word→Bool) :=
  (Finset.univ.filter (fun pair : Bits 2 × Fin 2=>
    read (write (Index.stored pair.1)) (Index.request pair.2 true)=
      HistoryCNF.binarySATLanguage (Index.word pair.1 pair.2 true))).card

theorem classical (write : Word→Bool) (read : Bool→Word→Bool) : rawScore write read≤6 := by
  simpa only [rawScore,Quantum.Pair.score,Index.binary_value,yesBit] using
    Quantum.Pair.one_bit (fun s=>write (Index.stored s)) (fun b i=>read b (Index.request i true))

def preparePair (pre : Word) := Quantum.Pair.state (recover 2 pre)
def measurePair (req : Word) (out : Bool) := if req=Index.request (0 : Fin 2) true then
  Quantum.projector out else Quantum.complementary out

theorem quantum_pair (s : Bits 2) (i : Fin 2) :
    Quantum.born (preparePair (Index.stored s))
      (measurePair (Index.request i true) (HistoryCNF.binarySATLanguage (Index.word s i true))) =
      if i=0 then 4/5 else 9/10 := by
  have different : Index.request (1:Fin 2) true≠Index.request (0:Fin 2) true := by
    intro eq
    have lengths:=congrArg List.length eq
    rw [Index.request_length,Index.request_length] at lengths
    exact (by norm_num [Nat.size_one,Nat.size_zero] : ¬(6+2*Nat.size 1=6+2*Nat.size 0)) lengths
  simp only [preparePair,recovered,Index.binary_value,yesBit]
  fin_cases i
  · simpa [measurePair] using (Quantum.Pair.measured s).1
  · simpa [measurePair,different] using (Quantum.Pair.measured s).2

end
end PhysicalPnp.IncidenceBag.Color.SAT.Menu.IndexFiles
