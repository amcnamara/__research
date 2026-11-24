import PhysicalPnp.IncidenceBagExamplesCompletion
import PhysicalPnp.IncidenceBagExamplesPruned

/-! Matched decisions using the growing explicit boundary tables. The two
clauses in an opposed pair can both be satisfied whenever the exterior hits
at least one of them. This gives a direct scan and a private witness even
though inclusion pruning retained all boundary rows. -/

namespace PhysicalPnp.IncidenceBag.Examples

private theorem covered_cons (b : Bool) (f : Bits n) (g : Bits (n+1)) :
    Covered (consBit b f) g ↔ (b=true ∨ g 0=true) ∧ Covered f (tailBits g) := by
  constructor
  · intro hits
    exact ⟨hits 0,fun i=>hits i.succ⟩
  · rintro ⟨first,rest⟩ i
    cases i using Fin.cases with
    | zero=>exact first
    | succ j=>exact rest j

/-- The second component budgets two indexed exterior-bit queries per pair.
Short circuiting the OR can save one of the queries. Each pair requires
one OR and one AND. -/
def pairScan : (k : ℕ)→Bits (slots k)→Bool×ℕ
  | 0,_=>(true,0)
  | k+1,g=>
    let head:=g (0 : Fin (slots k+2)) || g ((0 : Fin (slots k+1)).succ)
    let rest:=pairScan k (tailBits (tailBits g))
    (head && rest.1,2+rest.2)

def pairWitness : (k : ℕ)→Bits (slots k)→Bits k
  | 0,_=>nilBits
  | k+1,g=>consBit (g ((0 : Fin (slots k+1)).succ)) (pairWitness k (tailBits (tailBits g)))

theorem scan_reads (k : ℕ) (g : Bits (slots k)) : (pairScan k g).2=2*k := by
  induction k with
  | zero=>rfl
  | succ k ih=>change 2+_=2*(k+1); rw [ih]; omega

private theorem one_pair (x y : Bool) :
    ((y=true ∨ x=true) ∧ ((!y)=true ∨ y=true)) ↔ (x || y)=true := by
  cases x <;> cases y <;> decide

theorem witness_covers (k : ℕ) (g : Bits (slots k)) :
    Covered (pattern k (pairWitness k g)) g ↔ (pairScan k g).1=true := by
  induction k with
  | zero=>exact ⟨fun _=>rfl,fun _ i=>Fin.elim0 i⟩
  | succ k ih=>
    simp only [pattern,pairWitness,head_cons,tail_cons,covered_cons,←and_assoc]
    change ((_ ∨ _) ∧ (_ ∨ _)) ∧ Covered (pattern k _) _ ↔ (_ && _)=true
    rw [show tailBits g 0=g ((0 : Fin (slots k+1)).succ) from rfl,one_pair,ih,Bool.and_eq_true]

theorem scan_necessary (k : ℕ) (x : Bits k) (g : Bits (slots k))
    (valid : Covered (pattern k x) g) : (pairScan k g).1=true := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [pattern,covered_cons,covered_cons] at valid
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,ih _ _ valid.2.2⟩
    cases e:x 0 with
    | false=>exact Bool.or_eq_true_iff.mpr (.inl (valid.1.resolve_left (by simp [e])))
    | true=>exact Bool.or_eq_true_iff.mpr (.inr (valid.2.1.resolve_left (by simp [e])))

theorem opposed_decision (k : ℕ) (g : Bits (slots k)) :
    verdict (test (opposed k) g)=(pairScan k g).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [tested]
  constructor
  · rintro ⟨f,row,hits⟩
    obtain ⟨x,rfl⟩:=(pattern_iff ..).mp row
    exact scan_necessary k x g hits
  · intro yes
    exact ⟨_,(pattern_iff ..).mpr ⟨pairWitness k g,rfl⟩,(witness_covers k g).mpr yes⟩

private theorem scan_all (k : ℕ) : (pairScan k (allHit (slots k))).1=true := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact ih

/-- The first pair receives its one exterior hit exactly on the positive
instance. The other pairs see the same constant exterior in both instances. -/
def outlet (k : ℕ) (enabled : Bool) : Bits (slots (k+1)) :=
  consBit enabled (consBit false (allHit (slots k)))

theorem opposed_matched (k : ℕ) (b : Bool) :
    verdict (test (opposed (k+1)) (outlet k b))=b := by
  rw [opposed_decision]
  change ((b || false) && (pairScan k (allHit (slots k))).1)=b
  simp [scan_all]

theorem permissive_accepts (k : ℕ) (g : Bits k) : verdict (test (permissive k) g)=true := by
  apply (tested ..).mpr
  exact ⟨allHit k,by rw [permissive_table]; exact Finset.mem_univ _,fun _=>Or.inl rfl⟩

/-- Require one private bit in two unit clauses. The first unit is positive,
and the second unit has the supplied polarity. -/
def gate (t : Tree 0 0) (b : Bool) : Tree 0 0 :=
  .forgetVar (.forgetClause (.literal 0 0 b (.newClause
    (.forgetClause (.literal 0 0 true (.newClause (.newVar t)))))))

private theorem gate_eval (t : Tree 0 0) (b s : Bool) (w : t.Witness) :
    ((gate t b).evaluate nilBits (s,w)).1=(((t.evaluate nilBits w).1 && s) && (s==b)) := by
  simp [gate,Tree.evaluate,mark]

theorem gate_verdict (t : Tree 0 0) (b : Bool) :
    verdict (gate t b)=(verdict t && b) := by
  apply Bool.eq_iff_iff.mpr
  rw [verdict_iff,Bool.and_eq_true,verdict_iff]
  constructor
  · rintro ⟨⟨s,w⟩,ok⟩
    rw [gate_eval,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨yes,rfl⟩,last⟩:=ok
    exact ⟨⟨w,yes⟩,by simpa using last⟩
  · rintro ⟨⟨w,yes⟩,rfl⟩
    exact ⟨(true,w),by rw [gate_eval,yes]; rfl⟩

def permissiveClosed (k : ℕ) (b : Bool) : Tree 0 0 :=
  gate (test (permissive k) (fun _=>false)) b

def opposedClosed (k : ℕ) (b : Bool) : Tree 0 0 := test (opposed (k+1)) (outlet k b)

theorem permissive_matched (k : ℕ) (b : Bool) : verdict (permissiveClosed k b)=b := by
  simp [permissiveClosed,gate_verdict,permissive_accepts]

theorem matched_formulas (k : ℕ) (b : Bool) :
    ((∃x,(Formula.compile (permissiveClosed k b)).eval x=true) ↔ b=true) ∧
    ((∃x,(Formula.compile (opposedClosed k b)).eval x=true) ↔ b=true) := by
  rw [←Formula.verdict_sat,←Formula.verdict_sat,permissive_matched,opposedClosed,opposed_matched]
  simp

open private capacity clause_cap var_cap literal_cap from PhysicalPnp.IncidenceBagExamplesPruned

private theorem drop_cap (t : Tree v (c+1)) : t.forgetClause.pruned.card≤t.pruned.card :=
  (capacity _).trans (Finset.card_image_le.trans (Finset.card_filter_le ..))

private theorem forget_cap (t : Tree (v+1) c) : t.forgetVar.pruned.card≤t.pruned.card :=
  (capacity _).trans Finset.card_image_le

private theorem top_le_peak (t : Tree v c) : t.pruned.card≤peak t := by
  cases t <;> simp [peak]

private theorem close_peak (c : ℕ) (t : Tree 0 c) : peak (close c t)≤peak t := by
  induction c with
  | zero=>exact Nat.le_refl _
  | succ c ih=>
    exact (ih t.forgetClause).trans (max_le ((drop_cap t).trans (top_le_peak t)) (le_refl _))

private theorem empty_peak (c : ℕ) : peak (external c (fun _=>false))≤1 := by
  induction c with
  | zero=>exact Nat.le_refl _
  | succ c ih=>
    let t:=external c (fun _=>false)
    exact max_le ((clause_cap t).trans ((top_le_peak t).trans ih)) ih

private theorem joined_peak (k : ℕ) : peak (test (permissive k) (fun _=>false))≤2 := by
  let l:=permissive k
  let r:=external k (fun _=>false)
  have left : l.pruned.card=1 := by simp [l,permissive_pruned]
  have right : r.pruned.card≤1 := (top_le_peak r).trans (empty_peak k)
  have joinBound : (l.join r).pruned.card≤1 := by
    apply (capacity _).trans
    apply Finset.card_image_le.trans
    apply (Finset.card_filter_le ..).trans
    simpa [left] using right
  apply (close_peak k (l.join r)).trans
  change max (l.join r).pruned.card (max (peak l) (peak r))≤2
  exact max_le (joinBound.trans (by decide)) (max_le (permissive_peak k) ((empty_peak k).trans (by decide)))

/-- The storage bound also holds at all nodes of the complete positive
and negative permissive charts, including the join and the two final units. -/
theorem permissive_closed_peak (k : ℕ) (b : Bool) : peak (permissiveClosed k b)≤2 := by
  let t:=test (permissive k) (fun _=>false)
  have root : t.pruned.card≤1 := by
    simpa [Row,Bits] using t.pruned.card_le_univ
  have p:=joined_peak k
  have h₁:=var_cap t
  have h₂:=clause_cap t.newVar
  have h₃:=literal_cap t.newVar.newClause 0 0 true
  let a:=Tree.literal 0 0 true t.newVar.newClause
  have h₄:=drop_cap a
  have h₅:=clause_cap a.forgetClause
  have h₆:=literal_cap a.forgetClause.newClause 0 0 b
  let d:=Tree.literal 0 0 b a.forgetClause.newClause
  have h₇:=drop_cap d
  have h₈:=forget_cap d.forgetClause
  change max d.forgetClause.forgetVar.pruned.card (max d.forgetClause.pruned.card
    (max d.pruned.card (max a.forgetClause.newClause.pruned.card (max a.forgetClause.pruned.card
      (max a.pruned.card (max t.newVar.newClause.pruned.card (max t.newVar.pruned.card (peak t))))))))≤2
  change peak t≤2 at p
  change a.pruned.card≤_ at h₃
  change d.pruned.card≤_ at h₆
  omega

end PhysicalPnp.IncidenceBag.Examples
