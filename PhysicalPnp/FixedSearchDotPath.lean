import PhysicalPnp.FixedSearchDotSpacer

/-! Spell every greedy question in original coordinates, including the
descending list of earlier pins and the position of the zero-name pin. -/
namespace PhysicalPnp.FixedSearch.DotPath

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open DotWitness (width witness)

def prior (v : Bits d) (previous : List (Fin d)) : CNF (Fin d) :=
  previous.reverse.map (fun j => [(j,v j)])

def query (g : ℕ) (a b : Bits n) (i : Fin (width n)) : Word :=
  HistoryCNF.serialize (pin (prior (witness a b) ((List.finRange (width n)).take i.val) ++
    DotSpacer.formula g a b) i false)

private def value (v : Bits d) (i : Fin (List.range d).length) :=
  v ⟨i.val,by simpa using i.isLt⟩

private theorem value_spelling (v : Bits d) : List.ofFn (value v) = List.ofFn v := by
  rw [List.ofFn_eq_map,List.ofFn_eq_map,ParityWitness.coordinates,List.map_map]
  rfl

private theorem before_index (previous later : List (Fin d)) (i : Fin d)
    (all : previous ++ (i::later) = List.finRange d) : (List.finRange d).take i.val = previous := by
  have inside : previous.length < (List.finRange d).length := by rw [←all]; simp
  let j : Fin d := ⟨previous.length,by simpa using inside⟩
  have hit : (previous++(i::later))[previous.length]? = some i := by simp
  rw [all,List.getElem?_eq_getElem inside] at hit
  have same : j = i := by simpa [j] using Option.some.inj hit
  have idx := congrArg Fin.val same
  change previous.length = i.val at idx
  rw [←idx,←all]
  simp

private theorem issued (g : ℕ) (a b : Bits n) (previous later : List (Fin (width n)))
    (all : previous ++ later = List.finRange (width n)) (z : Word × Bool)
    (mem : z ∈ Disagreement.questions (value (witness a b))
      (Padded.dense (prior (witness a b) previous ++ DotSpacer.formula g a b)) (later.map Padded.coordinate)) :
    ∃i,z = (query g a b i,!(witness a b i)) := by
  induction later generalizing previous with
  | nil => simp [Disagreement.questions] at mem
  | cons i later ih =>
    rcases List.mem_cons.mp mem with head | tail
    · refine ⟨i,head.trans (Prod.ext ?_ rfl)⟩
      rw [query,before_index previous later i all,ParityWitness.dense_pin]
    · apply ih (previous ++ [i]) (by simpa using all)
      simpa only [prior,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons,
        List.cons_append] using tail

/-- Correct answers to these explicit canonical questions are sufficient
for an exact witness to pass the original parsed file's final check. -/
theorem checked (g : ℕ) (a b : Bits n) (ask : Word → Bool)
    (correct : ∀i,ask (query g a b i) = !(witness a b i)) :
    trial ask (DotSpacer.file g a b) = some (List.ofFn (witness a b)) := by
  let F := Padded.dense (DotSpacer.formula g a b)
  let ids := List.finRange (List.range (width n)).length
  let v := value (witness a b)
  have agrees (z : Word × Bool) (h : z ∈ Disagreement.questions v F ids) : ask z.1 = z.2 := by
    change z ∈ Disagreement.questions v F (List.finRange (List.range (width n)).length) at h
    rw [ParityWitness.coordinates] at h
    obtain ⟨i,rfl⟩ := issued g a b [] (List.finRange (width n)) rfl z h
    exact correct i
  have valid : F.eval v = true := by
    rw [show F = Padded.dense (DotSpacer.formula g a b) from rfl,Padded.dense,CNF.eval_relabel]
    exact (DotSpacer.forced g a b _).mpr rfl
  have bits := (Disagreement.path_iff ask v F ids).mpr agrees
  change (choose ask F ids).bits = (List.finRange (List.range (width n)).length).map v at bits
  rw [←List.ofFn_eq_map] at bits
  rw [trial,DotSpacer.parsed]
  change (if F.eval (assignment (choose ask F ids).bits) then some (choose ask F ids).bits else none) = _
  rw [bits,assignment_full,valid,if_pos rfl,value_spelling]

end PhysicalPnp.FixedSearch.DotPath
