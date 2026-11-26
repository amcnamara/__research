import PhysicalPnp.SingleRailPCGraph

/-! The actual ring contains a linear number of physical stations in the
numbers of vertices and edges. The binary file pays for their addresses. -/
namespace PhysicalPnp.SingleRailPC

open Std.Sat (CNF)
open IncidenceBag.Color (Edges)
open TernaryGridPC

private theorem count_flat (f : I→List V) (k : ℕ) (count : ∀i,(f i).length=k) (ls : List I) :
    (ls.flatMap f).length=k*ls.length := by
  induction ls with
  | nil => simp
  | cons i ls ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,count,ih,Nat.mul_succ]; omega

theorem graph_clauses (es : Edges n) : (sourceGraph es).length=4*n+3*es.length := by
  simp only [sourceGraph,CNF.relabel,List.length_map,Files.formula,List.length_append,
    count_flat Files.vertex 4 (fun _=>rfl), count_flat Files.edge 3 (fun _=>rfl),List.length_finRange]

private theorem keys (es : Edges n) (j : ℕ) :
    j∈SpectralRawFormula.occurrences (sourceGraph es) ↔
      ∃z : Fin n × Fin 3, Files.address z=j := by
  constructor
  · intro h
    obtain ⟨c,hc,hj⟩:=List.mem_flatMap.mp h
    obtain ⟨r,_,rfl⟩:=List.mem_map.mp hc
    obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hj
    obtain ⟨m,_,rfl⟩:=List.mem_map.mp hl
    exact ⟨m.1,rfl⟩
  · rintro ⟨⟨v,i⟩,rfl⟩
    have c : Files.atLeast v ∈ Files.formula es := List.mem_append.mpr
      (Or.inl (List.mem_flatMap.mpr ⟨v,List.mem_finRange _,List.mem_cons_self⟩))
    have lit : ((v,i),true)∈Files.atLeast v := by fin_cases i <;> simp [Files.atLeast]
    apply List.mem_flatMap.mpr
    refine ⟨(Files.atLeast v).relabel Files.address,List.mem_map.mpr ⟨_,c,rfl⟩,?_⟩
    exact List.mem_map.mpr ⟨(Files.address (v,i),true),List.mem_map.mpr ⟨_,lit,rfl⟩,rfl⟩

private theorem packed (es : Edges n) :
    WiringSATTriples.source (Files.word es) = SpectralRawFormula.pack (sourceGraph es) := by
  let p:=SpectralRawFormula.pack (sourceGraph es)
  have read : SpectralRawFormula.parse (Files.word es)=some p := by
    rw [SpectralRawFormula.parse,Files.parsed_address]
    rfl
  have none : []∉p.formula := by
    intro bad
    apply source_nonempty es
    rw [←SpectralRawFormula.restore (sourceGraph es)]
    exact List.mem_map.mpr ⟨[],bad,rfl⟩
  unfold WiringSATTriples.source
  rw [read]
  change WiringSATTriples.clean p=p
  exact if_neg none

theorem graph_names (es : Edges n) : (WiringSATTriples.source (Files.word es)).names.length=3*n := by
  rw [packed,SpectralRawFormula.exact_size]
  have eq_ : (SpectralRawFormula.occurrences (sourceGraph es)).toFinset =
      (Finset.univ : Finset (Fin n×Fin 3)).image Files.address := by
    ext j
    simp [keys]
  rw [eq_,Finset.card_image_of_injective _ (show Function.Injective (Files.address (n:=n)) from
    Fin.val_injective.comp finProdFinEquiv.injective)]
  simp [Nat.mul_comm]

private theorem records_eq (f : CNF I) : LocalCNF.records f=f.length+(f.map List.length).sum := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    change 1+c.length+LocalCNF.records cs=cs.length+1+(c.length+(cs.map List.length).sum)
    omega

theorem graph_stations (es : Edges n) :
    SingleRailSAT.stations (Files.word es)=210*(3+51*n+33*es.length) := by
  let w:=Files.word es
  let p:=WiringSATTriples.source w
  have back : p.formula.relabel p.names.get=sourceGraph es :=
    original_eq w _ (Files.parsed_address es) (source_nonempty es)
  have rowCount : p.formula.length=4*n+3*es.length := by
    calc p.formula.length = (sourceGraph es).length := by
            simpa only [CNF.relabel,List.length_map] using congrArg List.length back
         _ = _ := graph_clauses es
  have records : LocalCNF.records p.formula=13*n+9*es.length := by
    rw [←LocalCNF.records_relabel p.formula p.names.get,back,sourceGraph,LocalCNF.records_relabel,
      ←LocalCNF.records_relabel (Files.formula es) finProdFinEquiv]
    exact Files.records es
  have litCount : LocalReferenceSpin.literalCount p.formula=9*n+6*es.length := by
    rw [records_eq] at records
    unfold LocalReferenceSpin.literalCount
    omega
  rw [SingleRailSAT.stations,WiringSATTriples.board_length]
  change 30*(3+p.names.length+3*p.formula.length+4*LocalReferenceSpin.literalCount p.formula)*7=_
  have names : p.names.length=3*n := graph_names es
  rw [rowCount,litCount,names]
  ring

theorem graph_bits (es : Edges n) :
    let s:=210*(3+51*n+33*es.length)
    (SingleRailSAT.tapeFile (Files.word es)).length ≤ 1+(2*(4*s).size+3)*(39*s) := by
  simpa only [SingleRailSAT.tapeFile_eq,graph_stations]
    using SingleRailSAT.bit_bound (Files.word es)

/-- Each site charge includes the sign, the occurrence header and its
framed address. Summation counts the emitted bits without allocating them. -/
def bitCensus (s : ℕ) : ℕ :=
  let f (i : Fin s) (k : Fin 4) := 3+2*SerializedCNFSize.digits (finProdFinEquiv (i,k)).val
  1+(∑ i : Fin s, (24+3*(f i 0+f (SharingCircle.rot s i) 0+f i 0+f i 1+2*f i 2+2*f i 3)))+
    ∑ i : Fin s, (3*f i 1)

open private file_bytes fixedFee fee from PhysicalPnp.SharingCircleSize

theorem actual_bits (w : Word) : (SingleRailSAT.tapeFile w).length=bitCensus (SingleRailSAT.stations w) := by
  rw [SingleRailSAT.tapeFile_eq,SingleRailSAT.file_eq,file_bytes]
  rfl

theorem graph_bits_exact (es : Edges n) :
    (SingleRailSAT.tapeFile (Files.word es)).length=bitCensus (210*(3+51*n+33*es.length)) := by
  rw [actual_bits,graph_stations]

end PhysicalPnp.SingleRailPC
