import PhysicalPnp.IncidenceBagColorTwoThirdSearch
import Mathlib.Combinatorics.SimpleGraph.Path

/-! The deletion reader's obstruction is the exact vertex set of a simple odd
cycle. A selected loop is a length-one cycle. The proof uses paths in the
already two-colorable edge prefix. The executable reader only needs the set. -/
namespace PhysicalPnp.IncidenceBag.Color.Third
namespace Obstruction

def Near (E : Edges n) (u v : Fin n) := (u,v)∈E ∨ (v,u)∈E

private theorem near_symm {E : Edges n} {u v : Fin n} (h : Near E u v) : Near E v u := h.symm

inductive Trace (E : Edges n) : Fin n→Fin n→List (Fin n)→Prop where
  | stop (i) : Trace E i i []
  | step {i j k rest} : Near E i j → Trace E j k rest → Trace E i k (j::rest)

private theorem near_mono {E F : Edges n} (h : E⊆F) {i j : Fin n} (p : Near E i j) : Near F i j :=
  p.imp (fun ok=>h ok) (fun ok=>h ok)

private theorem Trace.mono {E F : Edges n} (h : E⊆F) {i j : Fin n} {vs} (p : Trace E i j vs) : Trace F i j vs := by
  induction p with
  | stop i=>exact .stop i
  | step e _ ih=>exact .step (near_mono h e) ih

private theorem Trace.last_mem {E : Edges n} {i j : Fin n} {vs} (p : Trace E i j vs) : j∈i::vs := by
  induction p with
  | stop=>simp
  | step _ _ ih=>exact List.mem_cons_of_mem _ ih

private theorem Trace.alternate {E : Edges n} {S : Sites n} {u v : Fin n} {vs : List (Fin n)}
    (p : Trace E u v vs) (inside : ∀i∈u::vs,i∈S) (x : Bits n)
    (good : ∀e∈E,e.1∈S→e.2∈S→x e.1≠x e.2) :
    x u=(x v ^^ decide (vs.length%2=1)) := by
  induction p with
  | stop=>simp
  | @step i j k rest edge path ih=>
    have onI:=inside i (by simp)
    have onJ:=inside j (by simp)
    have diff : x i≠x j := edge.elim (fun he=>good _ he onI onJ) (fun he=>(good _ he onJ onI).symm)
    have flip : x i=!(x j) := by cases a:x i <;> cases b:x j <;> simp_all
    have trail:=ih (fun s hs=>inside s (List.mem_cons_of_mem _ hs))
    have change_ : decide ((rest.length+1)%2=1) = !decide (rest.length%2=1) := by
      apply Bool.eq_iff_iff.mpr; simp; omega
    simp only [List.length_cons,change_]
    rw [flip,trail]
    cases x k <;> cases decide (rest.length%2=1) <;> rfl

/-- A non-repeating list, starting at first and ending at last, plus its
closing edge. Oddness allows length one exactly when the edge list has a loop. -/
structure Cycle (E : Edges n) where
  first : Fin n
  last : Fin n
  tail : List (Fin n)
  along : Trace E first last tail
  distinct : (first::tail).Nodup
  even : tail.length%2=0
  close : Near E last first

def Cycle.sites {E : Edges n} (c : Cycle E) : Sites n := (c.first::c.tail).toFinset

theorem Cycle.odd {E : Edges n} (c : Cycle E) : c.sites.card%2=1 := by
  rw [Cycle.sites,List.toFinset_card_of_nodup c.distinct,List.length_cons]
  have h:=c.even; omega

theorem Cycle.bad {E : Edges n} (c : Cycle E) : ¬Possible E c.sites := by
  rintro ⟨x,good⟩
  have inside (i : Fin n) (h : i∈c.first::c.tail) : i∈c.sites := List.mem_toFinset.mpr h
  have alternation:=c.along.alternate inside x good
  rw [c.even] at alternation
  have eq : x c.first=x c.last := by simpa using alternation
  have first:=inside _ (List.mem_cons_self)
  have last:=inside _ c.along.last_mem
  rcases c.close with h|h
  · exact good _ h last first eq.symm
  · exact good _ h first last eq

private def Cycle.extend {E F : Edges n} (c : Cycle E) (inc : E⊆F) : Cycle F :=
  ⟨c.first,c.last,c.tail,c.along.mono inc,c.distinct,c.even,near_mono inc c.close⟩

private def graph (E : Edges n) (S : Sites n) : SimpleGraph (Fin n) where
  Adj i j := i≠j ∧ i∈S ∧ j∈S ∧ Near E i j
  symm _ _ h:=⟨h.1.symm,h.2.2.1,h.2.1,near_symm h.2.2.2⟩
  loopless:=fun _ h=>h.1 rfl

private theorem support_trace {E : Edges n} {S : Sites n} {u v : Fin n} (p : (graph E S).Walk u v) :
    Trace E u v p.support.tail ∧ (u∈S→∀i∈p.support,i∈S) := by
  induction p with
  | nil=>exact ⟨.stop _,by simp⟩
  | @cons u j v edge p ih=>
    refine ⟨?_,?_⟩
    · change Trace E u v p.support
      rw [p.support_eq_cons]
      exact .step edge.2.2.2 ih.1
    · intro on i hi
      rcases List.mem_cons.mp hi with rfl|rest
      · exact on
      · exact ih.2 edge.2.2.1 i rest

/-- The first edge inconsistent with the earlier equations closes an
even-length simple path in the earlier two-colored graph. -/
theorem exists_cycle (E : Edges n) (S : Sites n) (bad : ¬Possible E S) :
    ∃c : Cycle E,c.sites⊆S := by
  classical
  induction E with
  | nil=>exact (bad ⟨fun _=>false,by simp⟩).elim
  | cons e E ih=>
    have inc : E⊆e::E := fun _ hi=>List.mem_cons_of_mem _ hi
    by_cases small : Possible E S
    · obtain ⟨x,good⟩:=small
      have force (y : Bits n) (old : ∀f∈E,f.1∈S→f.2∈S→y f.1≠y f.2) :
          e.1∈S ∧ e.2∈S ∧ y e.1=y e.2 := by
        by_contra! wrong
        apply bad
        refine ⟨y,fun f hf a b=>?_⟩
        rcases List.mem_cons.mp hf with rfl|tail
        · exact wrong a b
        · exact old f tail a b
      obtain ⟨on1,on2,same⟩:=force x good
      have connected : (graph E S).Reachable e.1 e.2 := by
        by_contra disconnect
        let reach (i : Fin n) := (graph E S).Reachable e.1 i
        let y : Bits n := fun i=>if reach i then !x i else x i
        have colored (f) (hf : f∈E) (a : f.1∈S) (b : f.2∈S) : y f.1≠y f.2 := by
          have differ:=good f hf a b
          have adj : (graph E S).Adj f.1 f.2 := ⟨fun eq=>differ (congrArg x eq),a,b,.inl hf⟩
          have equiv : reach f.1 ↔ reach f.2 := ⟨fun h=>h.trans adj.reachable,fun h=>h.trans adj.reachable.symm⟩
          by_cases left:reach f.1
          · simp [y,left,equiv.mp left,differ]
          · have right_ : ¬reach f.2 := fun h=>left (equiv.mpr h)
            simp [y,left,right_,differ]
        have impossible:=(force y colored).2.2
        have atFirst : reach e.1 := SimpleGraph.Reachable.rfl
        have away : ¬reach e.2 := disconnect
        simp [y,atFirst,away,same] at impossible
      obtain ⟨p,simple⟩:=connected.exists_isPath
      obtain ⟨tr,contain⟩:=support_trace p
      have inside : ∀i∈e.1::p.support.tail,i∈S := by rw [←p.support_eq_cons]; exact contain on1
      have parity:=tr.alternate inside x good
      rw [same] at parity
      have even : p.support.tail.length%2=0 := by
        rcases Nat.mod_two_eq_zero_or_one p.support.tail.length with h|h
        · exact h
        · rw [h] at parity
          cases bit:x e.2 <;> simp [bit] at parity
      refine ⟨⟨e.1,e.2,p.support.tail,tr.mono inc,?_,even,.inr (List.mem_cons_self)⟩,?_⟩
      · rw [←p.support_eq_cons]; exact simple.support_nodup
      · exact fun i hi=>inside i (List.mem_toFinset.mp hi)
    · obtain ⟨c,sub⟩:=ih small
      exact ⟨c.extend inc,sub⟩

/-- Thus the core used for branching has exactly the sites of an actual
simple odd cycle, even for loops, duplicate arcs and asymmetric edge storage. -/
theorem core_cycle (E : Edges n) (D : Sites n) (bad : ¬Possible E D) :
    ∃c : Cycle E,c.sites=(core E D).value := by
  obtain ⟨_,wrong,minimal⟩:=core_spec E D bad
  obtain ⟨c,sub⟩:=exists_cycle E _ wrong
  refine ⟨c,Finset.Subset.antisymm sub (fun i hi=>?_)⟩
  by_contra missing
  apply c.bad (possible_subset (minimal i hi) ?_)
  exact fun j hj=>Finset.mem_erase.mpr ⟨fun eq=>missing (eq ▸ hj),sub hj⟩

theorem Cycle.must_hit {E : Edges n} (c : Cycle E) {D T : Sites n}
    (sub : c.sites⊆D) (good : Valid E D T) : ∃i∈c.sites,i∈T := by
  by_contra! miss
  apply c.bad (possible_subset good.2.2 ?_)
  exact fun i hi=>Finset.mem_sdiff.mpr ⟨sub hi,miss _ hi⟩

/-- Every actual branch pivot belongs to the same certified cycle and is a
permitted nomination whose addition retains independence. -/
theorem picked_cycle (E : Edges n) (D H A : Sites n) (i : Fin n) (bad : ¬Possible E (D\H))
    (selected : pick E H A (core E (D\H)).value=some i) :
    ∃c : Cycle E,c.sites=(core E (D\H)).value ∧ i∈c.sites ∧ i∈A ∧ Free E (insert i H) := by
  obtain ⟨c,eq⟩:=core_cycle E _ bad
  exact ⟨c,eq,eq.symm ▸ (pick_mem selected).1,(pick_mem selected).2⟩

end Obstruction
end PhysicalPnp.IncidenceBag.Color.Third
