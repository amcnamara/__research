import PhysicalPnp.WiringContextualFamilyMatched

/-! On this second growing matched family a single input sign toggles the
ordinary verdict. It is the first literal of the thirteenth source clause.
All appended clauses occur in the original contextual file. -/
namespace PhysicalPnp.WiringContextual.Family.Bit
open Std.Sat (CNF)
open private frame emitLiteral from PhysicalPnp.HistoryCNF
open private payload terminated from PhysicalPnp.WiringSingleRailWriter
open private width_exact from PhysicalPnp.WiringContextualCensus

def stem := Raw.typed.take 12
def rest := Raw.typed.drop 13

def special (b : Bool) : CNF.Clause (Fin 40) := [(0,!b),(1,true),(19,true)]
def anchor : CNF.Clause (Fin 40) := [(36,true),(37,true),(38,true)]
def core (b : Bool) : CNF (Fin 40) := stem++special b::rest
def formula (k : ℕ) (b : Bool) : CNF (Fin 40) := core b++List.replicate k anchor
def input (k : ℕ) (b : Bool) := HistoryCNF.serialize (formula k b)
def file (k : ℕ) (b : Bool) := SingleRailSAT.file (input k b)

def witness (i : Fin 40) : Bool :=
  ([(4:ℕ),8,11,16,18,20,22,25,26,28,30,33,34,36]).contains i.val

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem repair : core false=Raw.typed ∧ (core true).eval witness=true ∧ anchor.eval witness=true ∧
    anchor∈Raw.typed := by decide +kernel

private def named (b : Bool) := (core b).relabel Fin.val
private def padRow := anchor.relabel Fin.val

theorem parse (k : ℕ) (b : Bool) : HistoryCNF.parse (input k b)=some (named b++List.replicate k padRow) := by
  simp [input,formula,HistoryCNF.parse_serialize,CNF.relabel,named,padRow]

private theorem original_rows (k : ℕ) : ∀c,c∈named false++List.replicate k padRow ↔ c∈Raw.named := by
  have same : named false=Raw.named := by
    rw [named,repair.1];exact Option.some.inj ((HistoryCNF.parse_serialize _).symm.trans Raw.parsed)
  have included : padRow∈named false := List.mem_map.mpr ⟨anchor,repair.1 ▸ repair.2.2.2,rfl⟩
  intro c
  rw [←same,List.mem_append]
  exact ⟨fun h=>h.elim id (fun e=>(List.mem_replicate.mp e).2 ▸ included),Or.inl⟩

private theorem uses (k : ℕ) : Uses (named false++List.replicate k padRow) Raw.named ∧
    Uses Raw.named (named false++List.replicate k padRow) :=
  ⟨fun c h=>⟨c,(original_rows k c).mp h,.refl _⟩,fun c h=>⟨c,(original_rows k c).mpr h,.refl _⟩⟩

theorem original (k : ℕ) (b : Bool) : HistoryCNF.BinarySAT (input k b) ↔ b=true := by
  cases b with
  | false => exact iff_of_false (negative (parse k false) (uses k).2) Bool.false_ne_true
  | true =>
    refine ⟨fun _=>rfl,fun _=>(HistoryCNF.serialize_sat_iff _).mpr ⟨witness,?_⟩⟩
    apply List.all_eq_true.mpr
    intro c h
    cases List.mem_append.mp h with
    | inl mem => exact List.all_eq_true.mp repair.2.1 _ mem
    | inr mem => rw [(List.mem_replicate.mp mem).2];exact repair.2.2.1

theorem compiled (k : ℕ) (b : Bool) : HistoryCNF.BinarySAT (file k b) ↔ b=true :=
  (SingleRailSAT.file_iff _).trans (original k b)

theorem models (k : ℕ) (b : Bool) : ProjectiveRing (input k b) := by
  cases b with
  | false => exact projective (parse k false) (uses k).1
  | true => exact positive_projection ((original k true).mpr rfl)

private def rowBits (c : CNF.Clause (Fin 40)) : Word := true::frame emitLiteral (c.relabel Fin.val)

private theorem bytes (F : CNF (Fin 40)) :
    HistoryCNF.serialize F=F.flatMap rowBits++[false] := by
  simpa only [HistoryCNF.serialize,payload,CNF.relabel,List.flatMap_map,Function.comp_def,rowBits]
    using (terminated (F.relabel Fin.val)).symm

def front := stem.flatMap rowBits++[true,true]
def tail_ (k : ℕ) := (rowBits (special false)).drop 3++(rest++List.replicate k anchor).flatMap rowBits++[false]

theorem spelling (k : ℕ) (b : Bool) : input k b=front++(!b)::tail_ k := by
  have token : rowBits (special b)=[true,true,!b]++(rowBits (special false)).drop 3 := by
    cases b <;> rfl
  simp only [input,formula,core,bytes,List.flatMap_append,List.flatMap_cons]
  rw [token]
  simp only [front,tail_,List.flatMap_append,List.append_assoc,List.cons_append,List.nil_append]

set_option maxRecDepth 32768 in
theorem address : front.length=431 := by
  have cost : (stem.map (fun c=>2+SerializedCNFSize.body c)).sum=429 := by
    simp only [SerializedCNFSize.body,width_exact]
    decide +kernel
  have len:=congrArg List.length (bytes stem)
  rw [SerializedCNFSize.exact_size,SerializedCNFSize.length,cost] at len
  simp only [front,List.length_append,List.length_cons,List.length_nil] at len ⊢
  omega

theorem sign (k : ℕ) (b : Bool) : (input k b)[431]?=some (!b) := by
  rw [spelling,←address,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

private theorem same_length (k : ℕ) (b : Bool) : (input k b).length=(input k false).length := by
  simp [spelling]

theorem input_length (k : ℕ) (b : Bool) : (input k b).length=3535+47*k := by
  rw [same_length k b]
  have old:=Raw.input_length
  rw [Raw.word,SerializedCNFSize.exact_size] at old
  unfold SerializedCNFSize.length at old
  have fee : 2+SerializedCNFSize.body anchor=47 := by
    simp only [SerializedCNFSize.body,width_exact];decide +kernel
  simp only [input,formula,repair.1,SerializedCNFSize.exact_size,SerializedCNFSize.length,List.map_append,
    List.sum_append,List.map_replicate,List.sum_replicate,fee,nsmul_eq_mul,Nat.cast_id]
  omega

private theorem supported {G : CNF ℕ} {c : CNF.Clause ℕ} (hc : c∈G) (k : ℕ) :
    (SpectralRawFormula.occurrences (G++List.replicate k c)).toFinset=(SpectralRawFormula.occurrences G).toFinset := by
  ext i
  simp only [List.mem_toFinset,SpectralRawFormula.occurrences,List.mem_flatMap,List.mem_append]
  constructor
  · rintro ⟨row,h,hi⟩
    exact ⟨row,h.elim id (fun e=>(List.mem_replicate.mp e).2 ▸ hc),hi⟩
  · rintro ⟨row,h,hi⟩;exact ⟨row,Or.inl h,hi⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem stats (b : Bool) : []∉named b ∧ padRow∈named b ∧
    (SpectralRawFormula.occurrences (named b)).toFinset.card=40 ∧
    (named b).length=120 ∧ ((named b).map List.length).sum=270 := by cases b <;> decide +kernel

theorem stations (k : ℕ) (b : Bool) : SingleRailSAT.stations (input k b)=311430+3150*k := by
  obtain ⟨clean,inside,names,rows,lits⟩:=stats b
  have nonemptyRow : padRow≠[] := by decide
  have nonemptyAll : []∉named b++List.replicate k padRow := by
    intro h
    cases List.mem_append.mp h with
    | inl mem => exact clean mem
    | inr mem => exact nonemptyRow (List.mem_replicate.mp mem).2.symm
  have count_ := station_census (parse k b) nonemptyAll
  simp only [supported inside k,List.length_append,List.length_replicate,List.map_append,List.sum_append,
    List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,show padRow.length=3 from rfl,names,rows,lits] at count_
  omega

theorem file_length (k : ℕ) : (file k true).length=(file k false).length :=
  compiled_bits ((stations k true).trans (stations k false).symm)

/-- Both files attain the same quadratic-table energy. Their integral
single-bit ground levels differ by at least two in unit penalty energy. -/
theorem readouts (k : ℕ) :
    (∃(Y : WiringProjective.Moments.Witness (SharingCircle.rot _) (SingleRailSAT.program (input k true)))
      (N : WiringProjective.Moments.Witness (SharingCircle.rot _) (SingleRailSAT.program (input k false))),
      WiringProjective.Moments.energy Y=WiringProjective.Moments.energy N) ∧
    SingleRailSAT.Spin.minimum (input k true)+2≤SingleRailSAT.Spin.minimum (input k false) := by
  have same:=(stations k true).trans (stations k false).symm
  obtain ⟨Y,_⟩:=relaxed (models k true)
  obtain ⟨N,_⟩:=relaxed (models k false)
  refine ⟨⟨Y,N,matched_energy same Y N⟩,?_⟩
  have ys:=(SingleRailSAT.Spin.gap _).1 ((original k true).mpr rfl)
  have ns:=(SingleRailSAT.Spin.gap _).2 (fun h=>Bool.false_ne_true ((original k false).mp h))
  have eq_ : (SingleRailSAT.stations (input k true):ℤ)=SingleRailSAT.stations (input k false) := by
    exact_mod_cast same
  omega

end PhysicalPnp.WiringContextual.Family.Bit
