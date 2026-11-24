import PhysicalPnp.SpectralRawFormula

/-! The signed-literal graph for a renamable-Horn deletion set. Each
clause contributes one edge per pair of occurrence positions. A repeated
literal can therefore force its vertex into every cover through a loop.
Gottlob and Szeider's vertex-cover connection is recalled in section 6 of
Razgon and O'Sullivan, *Almost 2-SAT is fixed-parameter tractable* (2009),
https://www.cs.le.ac.uk/people/ir45/papers/Almost2SAT.pdf. -/
namespace PhysicalPnp.VerifierMaskHornGraph

open Std.Sat
open scoped BigOperators

abbrev Vertex (v : ℕ) := Fin v × Bool
abbrev Edge (v : ℕ) := Vertex v × Vertex v

/-- One orientation of each undirected positional edge is sufficient. -/
def rowEdges : CNF.Clause (Fin v) → List (Edge v)
  | [] => []
  | l::ls => (ls.map (fun k=>(l,k))) ++ rowEdges ls

def edges (F : CNF (Fin v)) : List (Edge v) :=
  ((List.finRange v).map (fun i=>((i,false),(i,true)))) ++ F.flatMap rowEdges

def Covers (es : List (Edge v)) (C : Finset (Vertex v)) : Prop :=
  ∀ e∈es, e.1∈C ∨ e.2∈C

theorem matching (F : CNF (Fin v)) (i : Fin v) : ((i,false),(i,true))∈edges F := by simp [edges]

theorem row_covered (c : CNF.Clause (Fin v)) (C : Finset (Vertex v)) :
    Covers (rowEdges c) C ↔ c.countP (fun l=>decide (l∉C))≤1 := by
  induction c with
  | nil=>simp [Covers,rowEdges]
  | cons l cs ih=>
    have cons_ : Covers (rowEdges (l::cs)) C ↔
        (l∉C → ∀k∈cs,k∈C) ∧ Covers (rowEdges cs) C := by
      constructor
      · intro h
        refine ⟨fun hn k hk=>?_, fun e he=>h e (List.mem_append_right _ he)⟩
        exact (h (l,k) (List.mem_append_left _ (List.mem_map.mpr ⟨k,hk,rfl⟩))).resolve_left hn
      · rintro ⟨h,t⟩ e mem
        obtain mem | mem:=List.mem_append.mp mem
        · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp mem
          by_cases present:l∈C
          · exact Or.inl present
          · exact Or.inr (h present k hk)
        · exact t e mem
    rw [cons_,ih,List.countP_cons]
    by_cases present:l∈C
    · simp [present]
    · simp only [present,not_false_eq_true,true_implies,decide_true,if_true]
      constructor
      · rintro ⟨all_,_⟩
        have zero:cs.countP (fun k=>decide (k∉C))=0 := by simpa [List.countP_eq_zero] using all_
        omega
      · intro small
        have zero:cs.countP (fun k=>decide (k∉C))=0 := by omega
        exact ⟨by simpa [List.countP_eq_zero] using zero,by omega⟩

theorem covers_iff (F : CNF (Fin v)) (C : Finset (Vertex v)) : Covers (edges F) C ↔
    (∀i : Fin v,(i,false)∈C ∨ (i,true)∈C) ∧
      ∀ c∈F,c.countP (fun l=>decide (l∉C))≤1 := by
  constructor
  · intro h
    exact ⟨fun i=>h _ (matching F i),fun c hc=>(row_covered c C).mp
      (fun e he=>h e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,he⟩)))⟩
  · rintro ⟨base,rows⟩ e mem
    obtain hm | hr:=List.mem_append.mp mem
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp hm
      exact base i
    · obtain ⟨c,hc,he⟩:=List.mem_flatMap.mp hr
      exact (row_covered c C).mpr (rows c hc) e he

def deletions (C : Finset (Vertex v)) : Finset (Fin v) :=
  Finset.univ.filter (fun i=>(i,false)∈C ∧ (i,true)∈C)

def orientation (C : Finset (Vertex v)) (i : Fin v) : Bool := decide ((i,false)∈C)

private theorem counted (C : Finset (Vertex v)) :
    C.card=∑i : Fin v,((if (i,false)∈C then 1 else 0)+(if (i,true)∈C then 1 else 0)) := by
  calc
    C.card = ∑l : Vertex v,if l∈C then 1 else 0 := by simp
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool,add_comm]

theorem cover_decode (F : CNF (Fin v)) (C : Finset (Vertex v)) (cover : Covers (edges F) C) :
    C.card=v+(deletions C).card ∧ ∀c∈F,
      c.countP (fun l=>decide (l.1∉deletions C) && (l.2 == orientation C l.1))≤1 := by
  obtain ⟨base,rows⟩:=(covers_iff F C).mp cover
  constructor
  · rw [counted]
    calc
      _ = ∑i : Fin v, (1+(if i∈deletions C then 1 else 0) : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        have covered:=base i
        by_cases a:(i,false)∈C <;> by_cases b:(i,true)∈C <;> simp_all [deletions]
      _ = _ := by simp [Finset.sum_add_distrib]
  · intro c hc
    convert rows c hc using 1
    apply List.countP_congr
    rintro ⟨i,bit⟩ _
    have covered:=base i
    cases bit <;> by_cases a:(i,false)∈C <;> by_cases b:(i,true)∈C <;> simp_all [deletions,orientation]

/-- A designated orientation and deleted names describe a cover canonically. -/
def ofDeletion (D : Finset (Fin v)) (a : Fin v→Bool) : Finset (Vertex v) :=
  Finset.univ.filter (fun l=>l.1∈D ∨ l.2≠a l.1)

theorem ofDeletion_covered (F : CNF (Fin v)) (D : Finset (Fin v)) (a : Fin v→Bool)
    (horn : ∀c∈F,c.countP (fun l=>decide (l.1∉D) && (l.2 == a l.1))≤1) :
    Covers (edges F) (ofDeletion D a) := by
  apply (covers_iff ..).mpr
  constructor
  · intro i
    cases eq:a i <;> simp [ofDeletion,eq]
  · intro c hc
    convert horn c hc using 1
    apply List.countP_congr
    rintro ⟨i,b⟩ _
    by_cases mem:i∈D <;> cases b <;> cases eq:a i <;> simp [ofDeletion,mem,eq]

@[simp] theorem deletions_ofDeletion (D : Finset (Fin v)) (a : Fin v→Bool) : deletions (ofDeletion D a)=D := by
  ext i
  cases eq:a i <;> simp [deletions,ofDeletion,eq]

/-- The graph writer emits the complement matching and the full positional
pair list. This count charges repeats and loops too. -/
theorem row_edges_length (c : CNF.Clause (Fin v)) : (rowEdges c).length=c.length.choose 2 := by
  induction c with
  | nil=>rfl
  | cons l cs ih=>simp [rowEdges,ih,Nat.choose_succ_succ,Nat.add_comm]

theorem edges_length (F : CNF (Fin v)) :
    (edges F).length=v+(F.map (fun c=>c.length.choose 2)).sum := by
  simp [edges,List.length_flatMap,row_edges_length,Function.comp_def]

/-- A consecutive binary sign address for the integer indexed cover solver. -/
def numbering (v : ℕ) : Vertex v ≃ Fin (v*2) :=
  ((Equiv.refl (Fin v)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

def numberedEdges (F : CNF (Fin v)) : List (Fin (v*2) × Fin (v*2)) :=
  (edges F).map (fun e=>(numbering v e.1,numbering v e.2))

def numberedCover (C : Finset (Vertex v)) : Finset (Fin (v*2)) := C.map (numbering v).toEmbedding

def signedCover (C : Finset (Fin (v*2))) : Finset (Vertex v) := C.map (numbering v).symm.toEmbedding

theorem numbered_iff (F : CNF (Fin v)) (C : Finset (Fin (v*2))) :
    (∀e∈numberedEdges F,e.1∈C ∨ e.2∈C) ↔ Covers (edges F) (signedCover C) := by
  have at_ (l : Vertex v) : l∈signedCover C ↔ numbering v l∈C := by
    simp [signedCover,Equiv.apply_eq_iff_eq_symm_apply]
  constructor
  · intro h e mem
    rw [at_,at_]
    exact h _ (List.mem_map.mpr ⟨e,mem,rfl⟩)
  · intro h e mem
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem
    exact (h e he).imp (at_ _).mp (at_ _).mp

@[simp] theorem signed_numbered (C : Finset (Vertex v)) : signedCover (numberedCover C)=C := by
  ext l
  simp [signedCover,numberedCover,Equiv.apply_eq_iff_eq_symm_apply]

@[simp] theorem numbered_card (C : Finset (Vertex v)) : (numberedCover C).card=C.card := Finset.card_map _

@[simp] theorem signed_card (C : Finset (Fin (v*2))) : (signedCover C).card=C.card := Finset.card_map _

end PhysicalPnp.VerifierMaskHornGraph
