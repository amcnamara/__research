import PhysicalPnp.SingleRailPCCompiler

/-! Hard graph inputs can be supplied directly to the public native ring
compiler. Both proof systems use ordinary polynomials over the same field. -/
namespace PhysicalPnp.SingleRailPC

open Std.Sat (CNF)
open IncidenceBag.Color (Edges)
open TernaryGridPC
open TernaryGridPC.Files (ClauseAxiom)

def sourceGraph (es : Edges n) : CNF ℕ := (Files.formula es).relabel Files.address

theorem shape (es : Edges n) (c : CNF.Clause ℕ) (member : c∈sourceGraph es) :
    1≤c.length ∧ c.length≤3 := by
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp member
  simp only [CNF.Clause.relabel,List.length_map]
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨v,_,hv⟩:=List.mem_flatMap.mp h
    simp only [Files.vertex,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [Files.atLeast,Files.exclude]
  · obtain ⟨e,_,he⟩:=List.mem_flatMap.mp h
    obtain ⟨k,_,rfl⟩:=List.mem_map.mp he
    simp [Files.exclude]

theorem source_nonempty (es : Edges n) : []∉sourceGraph es := fun h=>Nat.not_succ_le_zero _ (shape es [] h).1

theorem raw_refutation (h : 0<n) (es : Edges n) (H : CNF ℕ)
    (printed : HistoryCNF.parse (SingleRailSAT.tapeFile (Files.word es))=some H) {d}
    (proof : Refutes (ClauseAxiom H) d) : Refutes (IndicatorAxiom es) (max 9 (3*d)) := by
  have first := compiler_refutation _ (sourceGraph es) H (Files.parsed_address es)
    (source_nonempty es) (fun c hc=>(shape es c hc).2) printed proof
  have second := Files.raw_refutation h es _ (Files.parsed_address es) first
  simpa only [←Nat.max_assoc, show max 3 9=9 from rfl] using second

theorem raw_lower_bound (h : 0<n) (es : Edges n) (H : CNF ℕ)
    (printed : HistoryCNF.parse (SingleRailSAT.tapeFile (Files.word es))=some H) {K : ℕ}
    (above : 9<K) (hard : ∀d, Refutes (IndicatorAxiom es) d → K≤d)
    {d} (proof : Refutes (ClauseAxiom H) d) : K≤3*d := by
  have := hard _ (raw_refutation h es H printed proof)
  omega

theorem raw_sat (es : Edges n) :
    HistoryCNF.BinarySAT (SingleRailSAT.tapeFile (Files.word es)) ↔
      ∃ c, IncidenceBag.Color.SAT.Proper es c := by
  rw [SingleRailSAT.tapeFile_eq,SingleRailSAT.file_iff,Files.raw_iff]

end PhysicalPnp.SingleRailPC
