import PhysicalPnp.ClauseSyndromeAxisShortage

/-! Each aligned cell is an edge between labels. An empty rail goes to a
distinguished ground vertex, which is never a demand. A Hall deficit survives
peeling the inside endpoint of any edge leaving the deficient set. Consequently
only whole ungrounded components need be considered, including in multigraphs
with loops or parallel edges. -/
namespace PhysicalPnp.ClauseSyndrome.Transversal

def neighborhood (cs : List (Cell r)) (s : Signal r) := s.biUnion (Axis.neighbors cs)

/-- No physical edge crosses from the chosen labels to any other label or to
ground. An empty rail never meets the set. -/
def Closed (cs : List (Cell r)) (s : Signal r) : Prop :=
  ∀c∈cs,(∃i∈s,i∈c.left) ↔ (∃i∈s,i∈c.right)

private theorem adjacent (cs : List (Cell r)) (s : Signal r) (j : Fin cs.length) :
    j∈neighborhood cs s ↔ ∃v∈s, Axis.Offers (cs.get j) v := by
  simp [neighborhood,Axis.neighbors]

private theorem neighborhood_mono (cs : List (Cell r)) {s t : Signal r} (sub : s⊆t) :
    neighborhood cs s⊆neighborhood cs t := by
  intro i h
  obtain ⟨v,vs,edge⟩ := (adjacent ..).mp h
  exact (adjacent ..).mpr ⟨v,sub vs,edge⟩

private theorem boundary (cs : List (Cell r)) (axes : Axis.Aligned cs) (s : Signal r)
    (open_ : ¬Closed cs s) :
    ∃v∈s,∃j∈neighborhood cs s, j∉neighborhood cs (s.erase v) := by
  classical
  unfold Closed at open_
  push_neg at open_
  obtain ⟨c,hc,broken⟩ := open_
  obtain ⟨j,eq⟩ := List.mem_iff_get.mp hc
  subst c
  have small := axes (cs.get j) (List.get_mem ..)
  have one (A B : Signal r) (tiny : A.card≤1) (inside : ∃v∈s,v∈A)
      (outside : ¬∃v∈s,v∈B) (ends : ∀v,Axis.Offers (cs.get j) v ↔ v∈A ∨ v∈B) :
      ∃v∈s,∃j∈neighborhood cs s, j∉neighborhood cs (s.erase v) := by
    obtain ⟨v,vs,va⟩ := inside
    refine ⟨v,vs,j,(adjacent ..).mpr ⟨v,vs,(ends v).mpr (Or.inl va)⟩,?_⟩
    intro shared
    obtain ⟨u,us,offered⟩ := (adjacent ..).mp shared
    obtain ⟨different,mem⟩ := Finset.mem_erase.mp us
    rcases (ends u).mp offered with ua|ub
    · exact different ((Finset.card_le_one.mp tiny) u ua v va)
    · exact outside ⟨u,mem,ub⟩
  rcases broken with ⟨l,no⟩|⟨no,rr⟩
  · exact one _ _ small.1 l (fun ⟨v,vs,hv⟩=>no v vs hv) (fun _=>Iff.rfl)
  · exact one _ _ small.2 rr (fun ⟨v,vs,hv⟩=>no v vs hv) (fun _=>or_comm)

/-- A private leaving edge loses at least one supplying cell when its inside
label is erased, so a minimal Hall obstruction is closed. -/
theorem closed_deficit (cs : List (Cell r)) (axes : Axis.Aligned cs) (s : Signal r)
    (bad : (neighborhood cs s).card<s.card) :
    ∃u⊆s,Closed cs u ∧ (neighborhood cs u).card<u.card := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  ·
    by_cases done_ : Closed cs s
    · exact ⟨s,Finset.Subset.rfl,done_,bad⟩
    obtain ⟨v,vs,j,yes,no⟩ := boundary cs axes s done_
    have less : (neighborhood cs (s.erase v)).card < (neighborhood cs s).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨neighborhood_mono _ (Finset.erase_subset ..),fun eq=>no (eq ▸ yes)⟩)
    have cut := Finset.card_erase_of_mem vs
    obtain ⟨u,sub,closed,short⟩ := ih (s.erase v) (Finset.erase_ssubset vs) (by omega)
    exact ⟨u,sub.trans (Finset.erase_subset ..),closed,short⟩

theorem match_budget (cs : List (Cell r)) (t : Signal r) (fit : Axis.Represents cs t)
    (s : Signal r) (sub : s⊆t) : s.card≤(neighborhood cs s).card := by
  obtain ⟨f,inj,h⟩ := fit
  let send (v : ↥s) : ↥(neighborhood cs s) :=
    ⟨f ⟨v.val,sub v.property⟩,(adjacent ..).mpr ⟨v.val,v.property,h _⟩⟩
  have one : Function.Injective send := by
    intro a b eq
    have same : (⟨a.val,sub a.property⟩ : ↥t)=⟨b.val,sub b.property⟩ :=
      inj (congrArg Subtype.val eq)
    exact Subtype.ext (congrArg (fun w : ↥t=>w.val) same)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective send one

/-- Exact Hall characterization after discarding every non-closed subset. -/
theorem component_hall (cs : List (Cell r)) (axes : Axis.Aligned cs) (t : Signal r) :
    Axis.Represents cs t ↔ ∀s⊆t,Closed cs s → s.card≤(neighborhood cs s).card := by
  constructor
  · intro fit s sub _
    exact match_budget _ _ fit _ sub
  · intro good
    by_contra no
    have rejected : (Axis.fit cs t).value=false := Bool.eq_false_iff.mpr (fun h=>no ((Axis.fit_matching ..).mp h))
    have report := (Axis.shortage_none cs t).trans rejected
    cases h : Axis.shortage cs t with
    | none => simp [h] at report
    | some u =>
      obtain ⟨sub,bad⟩ := Axis.shortage_checked cs t u h
      obtain ⟨v,vu,closed,short⟩ := closed_deficit cs axes u bad
      exact (Nat.not_lt_of_ge (good v (vu.trans sub) closed)) short

/-- The cut form of connectedness on the actual nonzero label sites. A
grounded component cannot itself be a nonempty closed subset. -/
def Cohesive (cs : List (Cell r)) : Prop :=
  ∀s,Closed cs s → s=∅ ∨ s=Finset.univ

/-- On a connected label board only the request for every label can be missed.
Count the actual neighboring cells, so all-zero cells buy no extra capacity. -/
theorem connected_matching (cs : List (Cell r)) (axes : Axis.Aligned cs) (connected : Cohesive cs)
    (t : Signal r) : Axis.Represents cs t ↔ t≠Finset.univ ∨ r≤(neighborhood cs Finset.univ).card := by
  constructor
  · intro fit
    by_cases full : t=Finset.univ
    · subst t
      exact Or.inr (by simpa using match_budget _ _ fit Finset.univ Finset.Subset.rfl)
    · exact Or.inl full
  · intro room
    apply (component_hall cs axes t).mpr
    intro s sub closed
    rcases connected s closed with rfl|rfl
    · simp
    · have eq : t=Finset.univ := Finset.eq_univ_of_forall (fun i=>sub (Finset.mem_univ i))
      simpa using room.resolve_left (not_not_intro eq)

end PhysicalPnp.ClauseSyndrome.Transversal
