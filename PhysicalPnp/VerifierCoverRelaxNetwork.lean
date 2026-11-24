import PhysicalPnp.VerifierCoverRelaxModel

/-! A pinned bipartite double cover as a numbered unit-capacity network.
Each input vertex has two unit terminal arcs. Each input edge has two directed
constraints, each with 2n+1 parallel arcs. A prescribed Boolean label identifies
both copies with the corresponding terminals before any arcs are emitted. -/
namespace PhysicalPnp.VerifierCoverRelax

open SignedCutFlow (Side Digraph source sink free terminal extend cross cap)

abbrev Site (n : ℕ) := Fin (n+n+2)
abbrev Arc (n : ℕ) := Site n × Site n

def heavy (n : ℕ) := 2*n+1

def port (p : Pins n) (right : Bool) (i : Fin n) : Site n := match p i with
  | none => free (if right then Fin.natAdd n i else Fin.castAdd n i)
  | some b => terminal (n+n) (if right then b else !b)

def selectedL (p : Pins n) (q : Site n→Bool) : Side n := fun i=> !(q (port p false i))
def selectedR (p : Pins n) (q : Site n→Bool) : Side n := fun i=>q (port p true i)

theorem selected_pins (p : Pins n) (q : Site n→Bool)
    (hs : q (source (n+n))=true) (ht : q (sink (n+n))=false)
    (i : Fin n) (b : Bool) (eq : p i=some b) : selectedL p q i=b ∧ selectedR p q i=b := by
  cases b <;> simp [selectedL,selectedR,port,eq,terminal,hs,ht]

def sideOf (u : Half n) : Site n→Bool :=
  extend (Fin.addCases (fun i=> !(lowerBit (u i))) (fun i=>upperBit (u i)))

theorem selected_bits (E : Edges n) (p : Pins n) (u : Half n) (ok : Feasible E p u) :
    selectedL p (sideOf u)=lowerBit ∘ u ∧ selectedR p (sideOf u)=upperBit ∘ u := by
  constructor
  · funext i
    cases pin : p i with
    | none => simp [selectedL,port,pin,sideOf,Function.comp_def]
    | some b =>
      have sel := selected_pins p (sideOf u) (SignedCutFlow.extend_source _) (SignedCutFlow.extend_sink _) i b pin
      exact sel.1.trans (pin_bits _ b (ok.2 i b pin)).1.symm
  · funext i
    cases pin : p i with
    | none =>
      change sideOf u (port p true i)=upperBit (u i)
      simp only [port,pin,if_true,sideOf,SignedCutFlow.extend_free,Fin.addCases_right]
    | some b =>
      have sel := selected_pins p (sideOf u) (SignedCutFlow.extend_source _) (SignedCutFlow.extend_sink _) i b pin
      exact sel.2.trans (pin_bits _ b (ok.2 i b pin)).2.symm

def soft (p : Pins n) : List (Arc n) :=
  List.ofFn (fun i=>(source (n+n),port p false i)) ++ List.ofFn (fun i=>(port p true i,sink (n+n)))

def hardPair (p : Pins n) (e : Fin n × Fin n) : List (Arc n) :=
  List.replicate (heavy n) (port p false e.1,port p true e.2) ++
  List.replicate (heavy n) (port p false e.2,port p true e.1)

def records (E : Edges n) (p : Pins n) : List (Arc n) := soft p ++ E.flatMap (hardPair p)

def arcCount (n m : ℕ) := 2*n+(2*heavy n)*m

theorem record_count (E : Edges n) (p : Pins n) : (records E p).length=arcCount n E.length := by
  have count (es : Edges n) : (es.flatMap (hardPair p)).length=2*heavy n*es.length := by
    induction es with
    | nil => simp
    | cons e es ih => simp [hardPair,ih,Nat.mul_succ]; omega
  simp [records,soft,count,arcCount]
  omega

private def useArc (q : Site n→Bool) (e : Arc n) := cross (q e.1) (q e.2)

private theorem soft_cost (p : Pins n) (q : Site n→Bool)
    (hs : q (source (n+n))=true) (ht : q (sink (n+n))=false) :
    ((soft p).map (useArc q)).sum=cost (labels (selectedL p q) (selectedR p q)) := by
  simp only [soft,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change cross (q (source (n+n))) (q (port p false i)) + cross (q (port p true i)) (q (sink (n+n))) =
    (amount (!(q (port p false i))) (q (port p true i))).val
  rw [hs,ht]
  cases q (port p false i) <;> cases q (port p true i) <;> rfl

private theorem hard_cost (p : Pins n) (q : Site n→Bool) (e : Fin n × Fin n) :
    ((hardPair p e).map (useArc q)).sum=heavy n*missed (selectedL p q) (selectedR p q) e := by
  simp [hardPair,useArc,missed,selectedL,selectedR,Nat.mul_add,List.sum_replicate]

private theorem list_cost (E : Edges n) (p : Pins n) (q : Site n→Bool) :
    ((E.flatMap (hardPair p)).map (useArc q)).sum=heavy n*misses E (selectedL p q) (selectedR p q) := by
  induction E with
  | nil => simp [misses]
  | cons e es ih =>
    change (((hardPair p e ++ es.flatMap (hardPair p)).map (useArc q)).sum)=
      heavy n*(missed _ _ e+misses es _ _)
    rw [List.map_append,List.sum_append,hard_cost,ih,Nat.mul_add]

/-- The indexed flow solver reads a retained endpoint array. -/
def indexed (es : List (Arc n)) : Digraph (n+n+2) es.length :=
  let a := es.toArray
  let get (i : Fin es.length) := a[i.val]'(by simp [a])
  ⟨fun i=>(get i).1,fun i=>(get i).2⟩

private theorem indexed_cost (es : List (Arc n)) (q : Site n→Bool) :
    cap (indexed es) q = (es.map (useArc q)).sum := by
  unfold cap
  rw [←List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem <;> simp [indexed,useArc]

theorem network_cost (E : Edges n) (p : Pins n) (q : Site n→Bool)
    (hs : q (source (n+n))=true) (ht : q (sink (n+n))=false) :
    cap (indexed (records E p)) q = cost (labels (selectedL p q) (selectedR p q)) +
      heavy n*misses E (selectedL p q) (selectedR p q) := by
  rw [indexed_cost,records,List.map_append,List.sum_append,soft_cost p q hs ht,list_cost]

theorem embed_cost (E : Edges n) (p : Pins n) (u : Half n) (ok : Feasible E p u) :
    cap (indexed (records E p)) (sideOf u)=cost u := by
  obtain ⟨l,r⟩:=selected_bits E p u ok
  rw [network_cost E p (sideOf u) (SignedCutFlow.extend_source _) (SignedCutFlow.extend_sink _),
    l,r,misses_bits E p u ok]
  have eq : labels (lowerBit ∘ u) (upperBit ∘ u)=u := funext fun i=>amount_bits (u i)
  simp [eq]

end PhysicalPnp.VerifierCoverRelax
