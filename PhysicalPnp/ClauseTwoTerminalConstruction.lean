import PhysicalPnp.ClauseTwoTerminalRaw
import PhysicalPnp.ClauseSyndromeWork

/-! Count the actual occurrence-address comparisons needed to write the endpoint
directory. Each suffix scan stops as soon as it finds the previous splice on
the same variable lane. The public formula and occurrence directory may be
indexed before this pass. -/
namespace PhysicalPnp.ClauseTwoTerminal.Construction

open LocalReferenceSpin (Formula allOccurrences)
open ClauseSyndrome (Counted)
open private occurrences_length from PhysicalPnp.LocalReferenceSpin

def seek (W : Wiring v c q) : List (Fin q)→Fin v→Bool→Counted (Fin (Size v c q))
  | [],i,_ => ⟨port q (variableStage c i).succ,0⟩
  | k::ks,i,b =>
    if i=(W k).variableId ∧ b=(W k).blocked then ⟨joint _ k,1⟩ else
      let tail := seek W ks i b
      ⟨tail.value,tail.calls+1⟩

theorem seek_spec (W : Wiring v c q) (ids : List (Fin q)) (i b) :
    (seek W ids i b).value=tip W ids i b ∧ (seek W ids i b).calls ≤ ids.length := by
  induction ids with
  | nil=>simp [seek,tip]
  | cons k ks ih=>by_cases h : i=(W k).variableId ∧ b=(W k).blocked <;> simp [seek,tip,h,ih.1,ih.2]

def root (W : Wiring v c q) (ids : List (Fin q)) (i : Fin v) : Counted (Contact (Size v c q)) :=
  let l := seek W ids i true
  let r := seek W ids i false
  let src := port q (variableStage c i).castSucc
  ⟨⟨⟨src,l.value⟩,⟨src,r.value⟩⟩,l.calls+r.calls⟩

def event (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) : Counted (Contact (Size v c q)) :=
  let old := seek W ks (W k).variableId (W k).blocked
  ⟨⟨⟨joint _ k,old.value⟩,stageArc q (clauseStage v (W k).clauseId)⟩,old.calls⟩

def roots (W : Wiring v c q) (ids : List (Fin q)) : List (Fin v)→Counted (List (Contact (Size v c q)))
  | []=>⟨[],0⟩
  | i::is=>
    let h := root W ids i
    let t := roots W ids is
    ⟨h.value::t.value,h.calls+t.calls⟩

def events (W : Wiring v c q) : List (Fin q)→Counted (List (Contact (Size v c q)))
  | []=>⟨[],0⟩
  | k::ks=>
    let h := event W k ks
    let t := events W ks
    ⟨h.value::t.value,h.calls+t.calls⟩

theorem root_rows (W : Wiring v c q) (ids : List (Fin q)) (is : List (Fin v)) :
    (roots W ids is).value=is.map (rootContact W ids) ∧ (roots W ids is).calls ≤ is.length*(2*ids.length) := by
  induction is with
  | nil=>simp [roots]
  | cons i is ih=>
    obtain ⟨l,lc⟩ := seek_spec W ids i true
    obtain ⟨r,rc⟩ := seek_spec W ids i false
    simp only [roots,List.map_cons,root,ih.1,l,r,rootContact,rootArc,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact ⟨trivial,by omega⟩

theorem event_rows (W : Wiring v c q) (ids : List (Fin q)) :
    (events W ids).value=laterContacts W ids ∧ 2*(events W ids).calls+ids.length ≤ ids.length^2 := by
  induction ids with
  | nil=>simp [events,laterContacts]
  | cons k ks ih=>
    obtain ⟨old,oc⟩ := seek_spec W ks (W k).variableId (W k).blocked
    simp only [events,laterContacts,event,old,occurrenceContact,ih.1,List.length_cons]
    exact ⟨trivial,by nlinarith [ih.2]⟩

def build (W : Wiring v c q) (ids : List (Fin q)) : Counted (List (Contact (Size v c q))) :=
  let a := roots W ids (List.finRange v)
  let b := events W ids
  ⟨a.value++b.value,a.calls+b.calls⟩

theorem work (W : Wiring v c q) (ids : List (Fin q)) :
    (build W ids).value=contacts W ids ∧
    2*(build W ids).calls+ids.length≤4*v*ids.length+ids.length^2 := by
  obtain ⟨r,rc⟩ := root_rows W ids (List.finRange v)
  obtain ⟨s,sc⟩ := event_rows W ids
  simp only [List.length_finRange] at rc
  exact ⟨congrArg₂ List.append r s,by change 2*(_+_)+_≤_; nlinarith⟩

theorem initial_file (v : Word) (p : SpectralRawFormula.Packed) (ok : SpectralRawFormula.parse v=some p) :
    (build (wiring p.formula) (order p.formula)).calls≤3*(v.length+1)^2 := by
  have enough := SpectralRawFormula.parse_budget v p ok
  have comparison := (work (wiring p.formula) (order p.formula)).2
  simp only [order,List.length_finRange,occurrences_length,LocalReferenceSpin.literalCount] at comparison
  have w : p.names.length+1≤v.length+1 := by omega
  have q : (p.formula.map List.length).sum≤v.length+1 := by omega
  have max : 4*(p.names.length+1)*(p.formula.map List.length).sum+(p.formula.map List.length).sum^2 ≤
      4*(v.length+1)*(v.length+1)+(v.length+1)^2 := by gcongr
  have capped := comparison.trans max
  rw [show 4*(v.length+1)*(v.length+1)+(v.length+1)^2=5*(v.length+1)^2 by ring] at capped
  unfold order
  omega

end PhysicalPnp.ClauseTwoTerminal.Construction
