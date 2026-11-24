import PhysicalPnp.ClauseThermalHiddenTripleBit
import PhysicalPnp.QuantumCoolingPinned
import PhysicalPnp.FiniteObservation

/-! One fixed sequential machine also reads every file in this family
without a supplied width. It follows the binary formula grammar and
remembers the fifteenth polarity in a saturating sixteen-state counter.
The tape budget includes the final input delimiter. -/
namespace PhysicalPnp.ClauseThermalHiddenTriple
open Std.Sat (CNF)
open ClauseThermalPinTomography (parityFile)
open QuantumCoolingPinned (Phase next scan)
open private signs from PhysicalPnp.QuantumCoolingPinned
open private emitFormula from PhysicalPnp.HistoryCNF

private abbrev Latch := Fin 16 × Bool

private def remember (s : Latch) (b : Bool) : Latch :=
  if h : s.1.val<15 then (⟨s.1.val+1,by omega⟩,b) else s

private def advance (s : Phase×Latch) (b : Bool) : Phase×Latch :=
  (next s.1 b,if s.1=.sign then remember s.2 b else s.2)

private theorem folded (src : Word) (p : Phase) (s : Latch) :
    (src.foldl advance (p,s)).2=((scan p src).1).foldl remember s := by
  induction src generalizing p s with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : p=.sign <;> simp [List.foldl,scan,advance,h,ih]

private theorem saturated (s : Bool) (bs : Word) : bs.foldl remember ((15,s) : Latch)=(15,s) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change bs.foldl remember (remember (15,s) b)=_
    exact ih

private theorem relabel_signs (F : CNF α) (ren : α→β) :
    (F.relabel ren).flatMap (List.map Prod.snd)=F.flatMap (List.map Prod.snd) := by
  simp [CNF.relabel,CNF.Clause.relabel,List.flatMap_map,List.map_map,Function.comp_def]

private theorem fifteenth (b : Bool) :
    ((parityFile b).flatMap (List.map Prod.snd)).foldl remember (0,false)=(15,b) := by
  cases b <;> decide +kernel

def scanVerdict (src : Word) : Bool := (src.foldl advance (.top,(0,false))).2.2

theorem scan_verdict (T : Triple n) (b : Bool) : scanVerdict (uniformFile T b)=b := by
  unfold scanVerdict
  rw [folded,uniformFile,HistoryCNF.serialize,signs,relabel_signs,relabel_signs,exposed,
    List.flatMap_append,relabel_signs,List.foldl_append,fifteenth,saturated]

private instance : Fintype Phase :=
  ⟨{.top,.clause,.sign,.tag,.digit,.done},fun p=>by cases p <;> decide⟩

/-- The scanner is uniform in n and T. It reaches its verdict by the
displayed clock on a sequential binary tape, including the delimiter. -/
theorem native_verdict : ∃ M : Machine,∀ (n : ℕ) (T : Triple n) (b : Bool),
    let src := uniformFile T b
    (M.run (M.initial src []) (src.length+1)).control=.halt (HistoryCNF.binarySATLanguage src) := by
  obtain ⟨M,clock⟩ := FiniteObservation.linear_scanner (Phase.top,((0,false):Latch)) advance (fun s=>s.2.2)
  refine ⟨M,fun n T b=>?_⟩
  dsimp only
  rw [clock]
  apply congrArg
  change scanVerdict (uniformFile T b)=_
  rw [scan_verdict,←indexed_verdict,verdictLookup,verdict_bit]
  rfl

end PhysicalPnp.ClauseThermalHiddenTriple
