import PhysicalPnp.WiringContextualCompile
import PhysicalPnp.WiringSATTriplesRaw

/-! One ordinary input file to the signed-CNF compiler whose classical
answer is negative. The four clauses spelling each ternary row share its
three-outcome measurement. A finite scan recovers a suitable row for each
parsed clause, and the compiler's actual name directories transport all
matrix entries to the printed numerical ports. -/
namespace PhysicalPnp.WiringContextual.Raw

open Std.Sat (CNF)
open SharingCircle (Triple)
open WiringProjective (IsProjection BoardModel)

def numbering : Site ≃ Fin 40 :=
  let aggregate : (Base × Bool) ≃ Fin 18 :=
    ((Equiv.refl Base).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let rest : ((Base × Bool) ⊕ Fin 4) ≃ Fin 22 :=
    (aggregate.sumCongr (Equiv.refl _)).trans finSumFinEquiv
  ((Equiv.refl Ray).sumCongr rest).trans finSumFinEquiv
def address (s : Site) : ℕ := (numbering s).val

theorem address_injective : Function.Injective address := Fin.val_injective.comp numbering.injective

def typed := (WiringResidue.formula WiringContextual.board).relabel numbering
def named := (WiringResidue.formula WiringContextual.board).relabel address
def word := HistoryCNF.serialize typed

theorem parsed : HistoryCNF.parse word=some named := by
  rw [word,HistoryCNF.parse_serialize,typed,CNF.relabel_relabel]
  rfl

theorem not_sat : ¬HistoryCNF.BinarySAT word := by
  rw [word,HistoryCNF.serialize_sat_iff]
  rintro ⟨x,h⟩
  exact no_boolean ⟨x ∘ numbering,(WiringResidue.checks ..).mp (by simpa [typed] using h)⟩

private def lookup {V : Type} {d : ℕ} (e : V ≃ Fin d) (v : V→Mat) (i : ℕ) : Mat :=
  if h:i<d then v (e.symm ⟨i,h⟩) else 0

private theorem lookup_at {V : Type} {d : ℕ} (e : V ≃ Fin d) (v : V→Mat) (s : V) :
    lookup e v (e s).val=v s := by simp [lookup,(e s).isLt]

private theorem lookup_projective {V : Type} {d : ℕ} (e : V ≃ Fin d) (v : V→Mat)
    (p : ∀s,IsProjection (v s)) (i : ℕ) : IsProjection (lookup e v i) := by
  by_cases h:i<d <;> simp [lookup,h,p,WiringProjective.zero]

def numeric : ℕ → Mat := lookup numbering projector

private theorem numeric_at (s : Site) : numeric (address s)=projector s := lookup_at numbering projector s

def port (t : Triple Site) : Fin 3 → Site := ![t.a,t.b,t.c]

private theorem port_inj (t : Triple Site) (ht : t∈WiringContextual.board) :
    Function.Injective (port t) := by
  obtain ⟨ab,ac,bc⟩ := shape.2.2 t ht
  intro i j
  fin_cases i <;> fin_cases j <;> simp [port,ab,ac,bc,ab.symm,ac.symm,bc.symm]

private theorem outcome_at (t : Triple Site) (ht : t∈WiringContextual.board) (k : Fin 3) :
    (rowContext t ht).outcome k=projector (port t k) := by fin_cases k <;> rfl

def sees (t : Triple Site) (k : Fin 3) (i : ℕ) : Bool := decide (i=address (port t k))

private theorem source_one (t : Triple Site) (ht : t∈WiringContextual.board) (k : Fin 3) :
    t.Holds (sees t k ∘ address) := by
  obtain ⟨ab,ac,bc⟩ := shape.2.2 t ht
  fin_cases k <;> simp [Triple.Holds,Function.comp_apply,sees,port,address_injective.eq_iff,
    ab,ac,bc,ab.symm,ac.symm,bc.symm]

private theorem local_name (t : Triple Site) (c : CNF.Clause Site) (hc : c∈t.rows)
    (l : Site × Bool) (hl : l∈c) : ∃j,l.1=port t j := by
  have loc : l.1=t.a ∨ l.1=t.b ∨ l.1=t.c := by
    simp only [Triple.rows,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;> aesop
  rcases loc with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

private theorem agree_at (t : Triple Site) (ht : t∈WiringContextual.board) (j : Fin 3) :
    (rowContext t ht).event (fun i => sees t i (address (port t j)))=numeric (address (port t j)) := by
  have eq_ : (fun i => sees t i (address (port t j)))=(fun i => decide (i=j)) := by
    funext i; simp [sees,address_injective.eq_iff,(port_inj t ht).eq_iff,eq_comm]
  rw [eq_,Context.event_single,outcome_at,numeric_at]

def packet (t : Triple Site) := t.rows.relabel address

def packetLaw (t : Triple Site) (ht : t∈WiringContextual.board) (c : CNF.Clause ℕ)
    (mem : c∈packet t) : ClauseLaw c numeric where
  toContext := rowContext t ht
  truth := sees t
  satisfy k := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    rw [CNF.Clause.eval_relabel]
    exact List.all_eq_true.mp ((t.checked _).mpr (source_one t ht k)) d hd
  agree l hl := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    obtain ⟨j,hj⟩ := local_name t d hd u hu
    change (rowContext t ht).event (fun k => sees t k (address u.1))=numeric (address u.1)
    rw [hj,agree_at]

private theorem has_packet (c : CNF.Clause ℕ) (mem : c∈named) :
    ∃t∈WiringContextual.board,c∈packet t := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  obtain ⟨t,ht,hc⟩ := List.mem_flatMap.mp hd
  exact ⟨t,ht,List.mem_map.mpr ⟨d,hc,rfl⟩⟩

/-- Look up the first of the thirty contexts which contains the actual clause. -/
def law (c : CNF.Clause ℕ) (mem : c∈named) : ClauseLaw c numeric :=
  let pred (t : Triple Site) := decide (c∈packet t)
  let owner := WiringContextual.board.find? pred
  have hit : owner.isSome := List.find?_isSome.mpr (by simpa [pred] using has_packet c mem)
  let t := owner.get hit
  have eq_ : WiringContextual.board.find? pred=some t := (Option.some_get hit).symm
  have member : pred t=true := List.find?_some eq_
  packetLaw t (List.mem_of_find?_eq_some eq_) c (of_decide_eq_true member)

private theorem no_empty : []∉named := by
  intro h
  obtain ⟨t,_,mem⟩ := has_packet [] h
  simp [packet,Triple.rows,CNF.relabel,CNF.Clause.relabel] at mem

theorem packed : WiringSATTriples.source word=SpectralRawFormula.pack named := by
  have h : []∉(SpectralRawFormula.pack named).formula := by
    intro mem
    apply no_empty
    rw [←SpectralRawFormula.restore named]
    exact List.mem_map.mpr ⟨[],mem,rfl⟩
  simp [WiringSATTriples.source,SpectralRawFormula.parse,parsed,WiringSATTriples.clean,h]

private theorem restored : (WiringSATTriples.source word).formula.relabel
    (WiringSATTriples.source word).names.get=named := by
  rw [packed,SpectralRawFormula.restore]

def pull (f : α→β) (c : CNF.Clause α) (P : β → Mat) (C : ClauseLaw (c.relabel f) P) :
    ClauseLaw c (P ∘ f) where
  toContext := C.toContext
  truth i := C.truth i ∘ f
  satisfy i := by simpa using C.satisfy i
  agree l hl := C.agree (f l.1,l.2) (List.mem_map.mpr ⟨l,hl,rfl⟩)

abbrev source := WiringSATTriples.source word
def values : Fin source.names.length→Mat := numeric ∘ source.names.get

def clauses : Compiler.Laws source.formula values := fun c =>
  let keys := source.names.get
  have hit : (source.formula[c]).relabel keys ∈ named := by
    rw [←restored]; exact List.mem_map.mpr ⟨_,List.getElem_mem c.isLt,rfl⟩
  pull keys source.formula[c] numeric (law _ hit)

def siteProjector := Compiler.valuation source.formula values clauses

theorem typed_model : BoardModel (WiringSATTriples.compile source.formula) siteProjector :=
  Compiler.valuation_model source.formula values clauses (fun i => lookup_projective numbering projector
    (fun s => ⟨idempotent s,(hermitian s).eq⟩) (source.names.get i))

def rawProjector : ℕ → Mat := lookup (WiringSATTriples.numbering source.formula) siteProjector

theorem raw_model : BoardModel (WiringSATTriples.board word) rawProjector := by
  refine ⟨lookup_projective _ _ typed_model.1,?_⟩
  intro t ht
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp ht
  let e := WiringSATTriples.numbering source.formula
  change lookup e siteProjector (e u.a).val+lookup e siteProjector (e u.b).val+
    lookup e siteProjector (e u.c).val=1
  simp only [lookup_at]
  exact typed_model.2 u mem

theorem gap : (¬HistoryCNF.BinarySAT word) ∧ BoardModel (WiringSATTriples.board word) rawProjector :=
  ⟨not_sat,raw_model⟩

end PhysicalPnp.WiringContextual.Raw
