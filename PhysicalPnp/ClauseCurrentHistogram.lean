import PhysicalPnp.ClauseCurrentControls
import PhysicalPnp.PairShareDensity
import Mathlib.SetTheory.Cardinal.Finite

/-! Uniform enumeration on the parity-allowed affine subspace, BEFORE
rejecting any zero currents. Unselected sensors impose no constraint.
Each component has six independent bits. Every edge is a distinct nonzero
linear form, so observing one or two whole currents has exactly the same
distribution on the two graphs. In particular the result applies to any
equilibrium giving equal weight to the affine states and no other mass. -/
namespace PhysicalPnp.ClauseCurrent.Rings.Histogram

open scoped symmDiff
open ClauseWalsh (parity)
abbrev Bits := Fin 6→Bool
abbrev Wires := Edge 4
abbrev Sample := (Wires×Bool)→Bool
def route (star : Bool) := if star then petersen else prism

/-- Verified parity masks. Columns 0 to 4 are outer cable values and
column 5 is the inner seed. These short lists describe all 15 currents. -/
def mask (star : Bool) (e : Wires) : Finset (Fin 6) :=
  if e.1=0 then {e.2.castSucc}
  else if e.1=2 then ![{0,4},{0,1},{1,2},{2,3},{3,4}] e.2
  else if star then ![{5},{1,2,5},{1,2,3,4,5},{0,2,3,4,5},{0,4,5}] e.2
  else ![{5},{0,1,5},{0,2,5},{0,3,5},{0,4,5}] e.2

private theorem mask_graph (b : Bool) (v : Corners Wires) (h : v∈(graph (route b)).vertices) :
    mask b v.1 ∆ mask b v.2.1=mask b v.2.2 := by
  revert b v; set_option maxRecDepth 15000 in decide +kernel

theorem masks_nonempty (b : Bool) (e : Wires) : mask b e≠∅ := by revert b e; decide +kernel
theorem masks_injective (b : Bool) : Function.Injective (mask b) := by
  unfold Function.Injective; revert b; decide +kernel

def field (b : Bool) (u : Bits×Bits) (e : Wires) : Current :=
  (parity (mask b e) u.1,parity (mask b e) u.2)

def anchors (J : Wires→Current) : Bits×Bits :=
  (Fin.lastCases (J (inner 0)).1 (fun i=>(J (outer i)).1),Fin.lastCases (J (inner 0)).2 (fun i=>(J (outer i)).2))

private theorem mask_outer (b : Bool) (j : Pos 4) : mask b (outer j)={j.castSucc} := by simp [mask,outer]
private theorem mask_seed (b : Bool) : mask b (inner 0)={Fin.last 5} := by cases b <;> decide +kernel

@[simp] theorem anchors_field (b : Bool) (u : Bits×Bits) : anchors (field b u)=u := by
  apply Prod.ext <;> funext i <;> induction i using Fin.lastCases <;>
    simp only [anchors,field,mask_seed,mask_outer,ClauseWalsh.parity_singleton,Fin.lastCases_last,Fin.lastCases_castSucc]

def balanced (r : Pos 4→Pos 4) (J : Wires→Current) :=
  ∀v∈(graph r).vertices,add (J v.1) (J v.2.1)=J v.2.2

private theorem field_balanced (b : Bool) (u : Bits×Bits) : balanced (route b) (field b u) := by
  intro v hv
  simp only [field,add,←ClauseWalsh.parity_symmDiff,mask_graph b v hv]

private theorem conservation (r : Pos 4→Pos 4) (J : Wires→Current) :
    balanced r J ↔ (∀i,add (J (outer (previous i))) (J (outer i))=J (link i)) ∧
        ∀j,add (J (inner (previous j))) (J (inner j))=J (link (r j)) := by
  simp only [balanced,graph,List.forall_mem_append,List.forall_mem_map,List.mem_finRange,true_implies,outsideRow,insideRow]

theorem field_anchors (b : Bool) (J : Wires→Current) (bal : balanced (route b) J) : field b (anchors J)=J := by
  let A := field b (anchors J)
  obtain ⟨jo,ji⟩ := (conservation ..).mp bal
  obtain ⟨ao,ai⟩ := (conservation ..).mp (field_balanced b (anchors J))
  have front (j) : A (outer j)=J (outer j) := by simp [A,field,anchors,mask_outer]
  have start : A (inner 0)=J (inner 0) := by simp only [A,field,anchors,mask_seed,ClauseWalsh.parity_singleton,Fin.lastCases_last,Prod.mk.eta]
  have wire (i) : A (link i)=J (link i) := by
    have left := ao i
    change add (A (outer (previous i))) (A (outer i))=A (link i) at left
    rw [←left,front,front,jo]
  have back (i) : A (inner i)=J (inner i) := by
    induction i using Fin.induction with
    | zero => exact start
    | succ j ih =>
      have hA := ai j.succ
      change add (A (inner (previous j.succ))) (A (inner j.succ))=A (link (route b j.succ)) at hA
      have hJ := ji j.succ
      rw [previous,Fin.cases_succ,ih,wire,←hJ,previous,Fin.cases_succ] at hA
      simpa only [cancel] using congrArg (add (J (inner j.castSucc))) hA
  funext ⟨e,i⟩
  fin_cases e
  · exact front i
  · exact back i
  · exact wire i

/-- Physical observations fix the actual two-bit current at any specified
edge. Fixing `off` means that its forbidden-pair sensor fires. -/
def observed (b : Bool) (tests : List (Wires × Current)) := {x : Sample //
  (∀e∈(board (graph (route b))).equations,ClauseMatchedPairs.obey e x) ∧ ∀t∈tests,read x t.1=t.2}

private theorem base_iff (r : Pos 4→Pos 4) (x : Sample) :
    (∀e∈(board (graph r)).equations,ClauseMatchedPairs.obey e x) ↔ balanced r (read x) := by
  have law (a b c : Current) : (((!a.1) ^^ ((!b.1) ^^ (!c.1)))=true ∧
    ((!a.2) ^^ ((!b.2) ^^ (!c.2)))=true) ↔ add a b=c := by revert a b c; decide +kernel
  conv_lhs => rw [←emit_read x]
  simp only [board,List.forall_mem_flatMap,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,
    and_true,true_and,row,ClauseMatchedPairs.obey,ClauseMatchedPairs.parity,List.foldr_cons,List.foldr_nil,
    Bool.xor_false,emit,component,Bool.false_eq_true,if_false,if_true,law,balanced]

def Probe (b : Bool) (tests : List (Wires × Current)) (right : Bool) :=
  {z : Bits // ∀ t∈tests, parity (mask b t.1) z=component t.2 right}

def sampleEquiv (b : Bool) (ts : List (Wires × Current)) :
    observed b ts ≃ Probe b ts false × Probe b ts true where
  toFun x := by
    let J := read x.val
    have h := field_anchors b J ((base_iff ..).mp x.property.1)
    have sample (t) (mem : t∈ts) : field b (anchors J) t.1=t.2 := (congrFun h t.1).trans (x.property.2 _ mem)
    exact (⟨(anchors J).1,fun t ht=>congrArg Prod.fst (sample t ht)⟩,
      ⟨(anchors J).2,fun t ht=>congrArg Prod.snd (sample t ht)⟩)
  invFun s := by
    let u := (s.1.val,s.2.val)
    refine ⟨emit (field b u),(base_iff ..).mpr (by rw [read_emit]; exact field_balanced b u),?_⟩
    intro t ht
    rw [read_emit]
    exact Prod.ext (s.1.property t ht) (s.2.property t ht)
  left_inv x := by
    apply Subtype.ext
    exact (congrArg emit (field_anchors b (read x.val) ((base_iff ..).mp x.property.1))).trans (emit_read x.val)
  right_inv s := by
    apply Prod.ext <;> apply Subtype.ext <;>
      simp only [read_emit,anchors_field]

private theorem factor (b : Bool) (ts : List (Wires × Current)) :
    Nat.card (observed b ts)=Nat.card (Probe b ts false)*Nat.card (Probe b ts true) := by
  rw [Nat.card_congr (sampleEquiv b ts),Nat.card_prod]

private theorem empty_component (b side : Bool) : Nat.card (Probe b [] side)=64 := by
  let eq : Probe b [] side ≃ Bits := Equiv.subtypeUnivEquiv (fun _=>by simp)
  rw [Nat.card_congr eq,Nat.card_eq_fintype_card]
  simp [Bits,Fintype.card_fun]

private theorem one_component (b side : Bool) (e : Wires) (a : Current) :
    Nat.card (Probe b [(e,a)] side)=32 := by
  classical
  let s := mask b e
  let u := component a side
  let eq : Probe b [(e,a)] side ≃ {x : Bits // PairShareDensity.bit s false x=u} :=
    Equiv.subtypeEquivRight (fun x=>by simp [PairShareDensity.bit,s,u])
  rw [Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have h := PairShareDensity.balanced s (masks_nonempty b e) false u
  have size : PairShareDensity.oneCount s false u=(Finset.univ.filter (fun x:Bits=>PairShareDensity.bit s false x=u)).card := by
    simp [PairShareDensity.oneCount]
  rw [size] at h
  omega

private theorem two_component (b side : Bool) (e f : Wires) (distinct : e≠f) (a d : Current) :
    Nat.card (Probe b [(e,a),(f,d)] side)=16 := by
  classical
  let s := mask b e
  let t := mask b f
  let u := component a side
  let v := component d side
  let eq : Probe b [(e,a),(f,d)] side ≃ {x : Bits // PairShareDensity.bit s false x=u ∧ PairShareDensity.bit t false x=v} :=
    Equiv.subtypeEquivRight (fun x=>by simp [PairShareDensity.bit,s,t,u,v])
  rw [Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have diff : s≠t := fun he=>distinct (masks_injective b he)
  have h := PairShareDensity.four_count s t (masks_nonempty b e) (masks_nonempty b f) diff false false u v
  rw [PairShareDensity.pairCount_card] at h
  change 4*(Finset.univ.filter (fun x:Bits=>PairShareDensity.bit s false x=u ∧ PairShareDensity.bit t false x=v)).card=64 at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<4) h

theorem affine_count (b : Bool) : Nat.card (observed b [])=4096 := by
  rw [factor,empty_component,empty_component]

theorem single_count (b : Bool) (e : Wires) (a : Current) :
    Nat.card (observed b [(e,a)])=1024 := by rw [factor,one_component,one_component]

theorem pair_count (b : Bool) (e f : Wires) (distinct : e≠f) (a d : Current) :
    Nat.card (observed b [(e,a),(f,d)])=256 := by rw [factor,two_component b false e f distinct,two_component b true e f distinct]

/-- Exact probabilities of a named current and a pair of named currents
when all physical assignments obeying the parity equations are equally likely. -/
theorem uniform (b : Bool) (e f : Wires) (distinct : e≠f) (a d : Current) :
    (Nat.card (observed b [(e,a)]):ℚ) / Nat.card (observed b [])=1/4 ∧
    (Nat.card (observed b [(e,a),(f,d)]):ℚ) / Nat.card (observed b [])=1/16 := by
  rw [single_count,pair_count b e f distinct,affine_count]
  norm_num

end PhysicalPnp.ClauseCurrent.Rings.Histogram
