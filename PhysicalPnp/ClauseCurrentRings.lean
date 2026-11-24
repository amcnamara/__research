import PhysicalPnp.ClauseCurrent
import Mathlib.Data.List.FinRange

/-! A constructive reader for two equal cycles joined by a matching.
`route j` is the outer endpoint of the spoke incident with inner vertex
`j`. Given all outer edge colours and one inner seed, current conservation
determines every spoke and every remaining inner current. -/
namespace PhysicalPnp.ClauseCurrent.Rings

abbrev Pos (n : ℕ) := Fin (n+1)
abbrev Edge (n : ℕ) := Fin 3 × Pos n

def previous : Pos n → Pos n := Fin.cases (Fin.last n) Fin.castSucc

def outer (i : Pos n) : Edge n := (0,i)
def inner (i : Pos n) : Edge n := (1,i)
def link (i : Pos n) : Edge n := (2,i)

def outsideRow (i : Pos n) : Corners (Edge n) := (outer (previous i),outer i,link i)
def insideRow (route : Pos n→Pos n) (j : Pos n) : Corners (Edge n) :=
  (inner (previous j),inner j,link (route j))

def graph (route : Pos n→Pos n) : Incidence (Edge n) where
  edges := (List.finRange 3) ×ˢ (List.finRange (n+1))
  allEdges := fun ⟨q,i⟩=>List.mem_product.mpr ⟨List.mem_finRange q,List.mem_finRange i⟩
  vertices := (List.finRange (n+1)).map outsideRow ++ (List.finRange (n+1)).map (insideRow route)

theorem graph_size (r : Pos n→Pos n) : (graph r).edges.length=3*(n+1) ∧
    (graph r).vertices.length=2*(n+1) := by simp [graph,List.length_product,two_mul]

def spoke (out : Pos n→Fin 3) (i : Pos n) := add (colour (out (previous i))) (colour (out i))

def accumulate (s : Pos n→Current) (seed : Current) (i : Pos n) : Current :=
  Fin.induction seed (fun k prev=>add prev (s k.succ)) i

@[simp] theorem accumulate_zero (s : Pos n→Current) (seed : Current) : accumulate s seed 0=seed :=
  Fin.induction_zero ..

@[simp] theorem accumulate_succ (s : Pos n→Current) (seed : Current) (j : Fin n) :
    accumulate s seed j.succ=add (accumulate s seed j.castSucc) (s j.succ) := Fin.induction_succ ..

def inside (route : Pos n→Pos n) (out : Pos n→Fin 3) (seed : Fin 3) :=
  accumulate (fun j=>spoke out (route j)) (colour seed)

def infer (r : Pos n→Pos n) (o : Pos n→Fin 3) (t : Fin 3) (e : Edge n) : Current :=
  if e.1=0 then colour (o e.2) else if e.1=1 then inside r o t e.2 else spoke o e.2

@[simp] theorem infer_outer (r : Pos n→Pos n) (o : Pos n→Fin 3) (t : Fin 3) (i : Pos n) :
    infer r o t (outer i)=colour (o i) := by simp [infer,outer]
@[simp] theorem infer_inner (r : Pos n→Pos n) (o : Pos n→Fin 3) (t : Fin 3) (i : Pos n) :
    infer r o t (inner i)=inside r o t i := by simp [infer,inner]
@[simp] theorem infer_link (r : Pos n→Pos n) (o : Pos n→Fin 3) (t : Fin 3) (i : Pos n) :
    infer r o t (link i)=spoke o i := by simp [infer,link]

theorem laws (r : Pos n→Pos n) (J : Edge n→Current) :
    Conserves (graph r) J ↔ (∀e,J e≠off) ∧
      (∀i,add (J (outer (previous i))) (J (outer i))=J (link i)) ∧
      ∀j,add (J (inner (previous j))) (J (inner j))=J (link (r j)) := by
  simp only [Conserves,graph,List.forall_mem_append,List.forall_mem_map,List.mem_finRange,
    true_implies,outsideRow,insideRow]

/-- Only nonzero tests and the final wrap check remain after propagation. -/
def trial (r : Pos n→Pos n) (o : Pos n→Fin 3) (seed : Fin 3) : Bool :=
  let ins := inside r o seed
  (List.finRange (n+1)).all (fun i=>spoke o i != off && ins i != off) &&
    (add (ins (Fin.last n)) (colour seed) == spoke o (r 0))

theorem trial_iff (r : Pos n→Pos n) (o : Pos n→Fin 3) (t : Fin 3) :
    trial r o t=true ↔ Conserves (graph r) (infer r o t) := by
  rw [laws]
  simp only [trial,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,bne_iff_ne,
    beq_iff_eq,infer_outer,infer_link,infer_inner]
  constructor
  · rintro ⟨nz,wrap⟩
    refine ⟨?_,fun _=>rfl,?_⟩
    · rintro ⟨e,i⟩; fin_cases e
      · exact colour_nz _
      · exact (nz i).2
      · exact (nz i).1
    · apply Fin.cases
      · simpa only [previous,Fin.cases_zero,inside,accumulate_zero] using wrap
      · intro i
        simp only [previous,Fin.cases_succ,inside,accumulate_succ,cancel]
  · rintro ⟨nz,_,wrap⟩
    exact ⟨fun i=>⟨by simpa using nz (link i),by simpa using nz (inner i)⟩,
      by simpa [previous,inside] using wrap 0⟩

/-- Extract the independent knobs of a conserved solution. -/
def outerColours (J : Edge n→Current) (i : Pos n) := index (J (outer i))
def innerSeed (J : Edge n→Current) := index (J (inner 0))

theorem reconstruct (r : Pos n→Pos n) (J : Edge n→Current) (h : Conserves (graph r) J) :
    infer r (outerColours J) (innerSeed J)=J := by
  obtain ⟨nz,out,ins⟩ := (laws r J).mp h
  have base (i) : colour (outerColours J i)=J (outer i) := colour_index _ (nz _)
  have seed : colour (innerSeed J)=J (inner 0) := colour_index _ (nz _)
  have conn (i) : spoke (outerColours J) i=J (link i) := by simp only [spoke,base,out]
  have insideEq (j) : inside r (outerColours J) (innerSeed J) j=J (inner j) := by
    induction j using Fin.induction with
    | zero => simpa only [inside,accumulate_zero] using seed
    | succ i ih =>
      have step := ins i.succ
      rw [previous,Fin.cases_succ] at step
      change add (inside r (outerColours J) (innerSeed J) i.castSucc) (spoke (outerColours J) (r i.succ))=_
      rw [ih,conn,←step,cancel]
  funext ⟨q,i⟩
  fin_cases q
  · exact base i
  · exact insideEq i
  · exact conn i

end PhysicalPnp.ClauseCurrent.Rings
