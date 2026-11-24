import PhysicalPnp.OraclePhysicalPrefix

/-! A read clock alone suffices to diagonalize the concrete oracle
machines. The competing machines may compute for an unbounded number
of tape transitions between reads and diverge on other memories.
The proof collapses each deterministic stretch to its next query or halt.
Assigning a default leaf on infinite stretches is used only in the
existence proof for the oracle. It is not a halting algorithm. -/
namespace PhysicalPnp.OraclePhysical.Native

private inductive Event (M : Code) where
  | done (b : Bool)
  | ask (q : Word) (no yes : Config M)

private def view (M : Code) (s : Config M) : Config M ⊕ Event M :=
  match s.control with
  | .halt b=>.inr (.done b)
  | .live i=>match current M s i with
    | .done b=>.inr (.done b)
    | .step px pw d w op next=>.inl (advance s px pw d w op next)
    | .ask no yes=>.inr (.ask s.rev.reverse {s with control:=no} {s with control:=yes})

private inductive Reaches (M : Code) : Config M → Event M → Prop where
  | ready {s e} : view M s=.inr e → Reaches M s e
  | move {s v e} : view M s=.inl v → Reaches M v e → Reaches M s e

private theorem unique_event (h : Reaches M s e) (h' : Reaches M s e') : e=e' := by
  induction h with
  | ready atEvent=>
    cases h' with
    | ready other=>exact Sum.inr.inj (atEvent.symm.trans other)
    | move other _=>simp [atEvent] at other
  | move step _ ih=>
    cases h' with
    | ready other=>simp [step] at other
    | move other tail=>
      have eq:=Sum.inl.inj (step.symm.trans other)
      cases eq
      exact ih tail

private noncomputable def nextEvent (M : Code) (s : Config M) : Event M := by
  classical
  exact if h : ∃e,Reaches M s e then h.choose else .done false

private theorem on_event (h : Reaches M s e) : nextEvent M s=e := by
  classical
  have yes : ∃f,Reaches M s f := ⟨e,h⟩
  rw [nextEvent,dif_pos yes]
  exact unique_event yes.choose_spec h

private theorem moves (h : view M s=.inl v) : nextEvent M s=nextEvent M v := by
  classical
  have iff (e : Event M) : Reaches M s e ↔ Reaches M v e := by
    constructor
    · intro a
      cases a with
      | ready other=>simp [h] at other
      | move other tail=>
        obtain rfl:=Sum.inl.inj (h.symm.trans other)
        exact tail
    · exact Reaches.move h
  by_cases pos : ∃e,Reaches M s e
  · obtain ⟨e,hit⟩:=pos
    rw [on_event hit,on_event ((iff e).mp hit)]
  · have miss : ¬∃e,Reaches M v e := fun ⟨e,ev⟩=>pos ⟨e,(iff e).mpr ev⟩
    simp [nextEvent,pos,miss]

private noncomputable def foldReads (M : Code) : ℕ→Event M→Reader
  | _,.done b=>.leaf b
  | 0,.ask _ _ _=>.leaf false
  | k+1,.ask q no yes=>.ask q (fun b=>foldReads M k (nextEvent M (if b then yes else no)))

noncomputable def readTree (M : Code) (k : ℕ) (s : Config M) :=
  foldReads M k (nextEvent M s)

private theorem fold_cost (M : Code) (k : ℕ) (e : Event M) (a : Oracle) :
    (foldReads M k e).cost a≤k := by
  induction k generalizing e with
  | zero=>cases e <;> rfl
  | succ k ih=>cases e with
    | done b=>exact Nat.zero_le _
    | ask q no yes=>exact Nat.succ_le_succ (ih _)

theorem readTree_cost (M : Code) (k : ℕ) (s : Config M) (a : Oracle) : (readTree M k s).cost a≤k :=
  fold_cost M k _ a

private theorem stopped (M : Code) (k : ℕ) (s : Config M) (v : view M s=.inr (.done b)) :
    readTree M k s=.leaf b := by
  rw [readTree,on_event (Reaches.ready v)]; cases k <;> rfl

/-- Agreement with every actually halting execution that fits the read
budget, regardless of how many ordinary transitions it performs. -/
theorem readTree_complete (M : Code) (a : Oracle) (t k : ℕ) (s : Config M)
    (halt : (run M a t s).control=.halt b) (fits : (unroll M t s).cost a≤k) :
    (readTree M k s).run a=b := by
  induction t generalizing k s with
  | zero=>
    change s.control=.halt b at halt
    rw [stopped M k s (b:=b) (by simp [view,halt])]
    rfl
  | succ t ih=>
    have clocked : (unroll M (t+1) s).run a=b := by rw [unroll_run,halt]; rfl
    cases h : s.control with
    | halt v=>
      rw [stopped M k s (b:=v) (by simp [view,h])]
      simpa only [unroll,h,UniqueProbeTranscript.Tree.run] using clocked
    | live i=>
      cases action : current M s i with
      | done v=>
        rw [stopped M k s (b:=v) (by simp [view,h,action])]
        simpa only [unroll,h,action,UniqueProbeTranscript.Tree.run] using clocked
      | step px pw d w op next=>
        let after:=advance s px pw d w op next
        have v : view M s=.inl after := by simp [view,h,action,after]
        change (foldReads M k (nextEvent M s)).run a=b
        rw [moves v]
        exact ih k after (by simpa only [run,tick,h,action,after] using halt)
          (by simpa only [unroll,h,action,after] using fits)
      | ask no yes=>
        let after : Config M:={s with control:=if a s.rev.reverse then yes else no}
        have v : view M s=.inr (.ask s.rev.reverse {s with control:=no} {s with control:=yes}) := by
          simp [view,h,action]
        change (foldReads M k (nextEvent M s)).run a=b
        rw [on_event (Reaches.ready v)]
        cases k with
        | zero=>simp [unroll,h,action,UniqueProbeTranscript.Tree.cost,UniqueProbeTranscript.Tree.trace] at fits
        | succ k=>
          have use : (unroll M t after).cost a≤k := Nat.le_of_succ_le_succ
            (by simpa only [unroll,h,action,UniqueProbeTranscript.Tree.cost,UniqueProbeTranscript.Tree.trace] using fits)
          have result := ih k after (by simpa only [run,tick,h,action,after] using halt) use
          cases ans : a s.rev.reverse <;>
            simpa only [foldReads,readTree,UniqueProbeTranscript.Tree.run,ans,after,Bool.false_eq_true,if_false,if_true]
              using result

/-- Running time between addressed reads has no bound. The actual
machine must halt on every input to this one oracle. -/
def PolynomialReads (a : Oracle) (L : Language) :=
  ∃(M : Code) (p : Polynomial ℕ),∀x,∃t,(run M a t (initial M x [])).control=.halt (L x) ∧
    (tree M t x []).cost a≤p.eval x.length

theorem no_read_clock_after (B : ℕ) (base : Oracle) :
    ∃a : Oracle,(∀w : Word,w.length≤B → a w=base w) ∧ SparseAbove B a ∧
    InNP a (language a) ∧ ∀(M : Code) (p : Polynomial ℕ) (lower : ℕ),∃n>lower,
      ∀t,(run M a t (initial M (unary n) [])).control=.halt (language a (unary n)) →
        p.eval n<(tree M t (unary n) []).cost a := by
  obtain ⟨codes,onto⟩:=enumerate_clocks
  let readers (i n : ℕ) := readTree (codes i).1 ((codes i).2.eval n) (initial (codes i).1 (unary n) [])
  obtain ⟨a,fixed,sparse,hard⟩:=defeats_any_prefix B base readers
  refine ⟨a,fixed,sparse,native_verifier a,?_⟩
  intro M p lower
  obtain ⟨i,hi⟩:=onto (M,p)
  obtain ⟨n,long,fails⟩:=hard i p lower
  dsimp only [readers] at fails
  rw [hi] at fails
  refine ⟨n,long,fun t halts=>?_⟩
  apply Nat.lt_of_not_ge
  intro fits
  rcases fails with bad|over
  · exact bad (readTree_complete M a t (p.eval n) _ halts fits)
  · exact Nat.not_lt_of_ge (readTree_cost ..) over

theorem separates_reads_after (B : ℕ) (base : Oracle) :
    ∃a : Oracle,(∀w : Word,w.length≤B → a w=base w) ∧ SparseAbove B a ∧
      InNP a (language a) ∧ ¬ PolynomialReads a (language a) := by
  obtain ⟨a,fixed,sparse,verified,hard⟩:=no_read_clock_after B base
  refine ⟨a,fixed,sparse,verified,?_⟩
  rintro ⟨M,p,decides⟩
  obtain ⟨n,_,difficult⟩:=hard M p 0
  obtain ⟨t,halts,fast⟩:=decides (unary n)
  exact Nat.not_lt_of_ge (by simpa [unary] using fast) (difficult t halts)

/-- A single globally sparse memory has arbitrarily large YES and NO
unary inputs. Every concrete code and every fixed query clock fails on
an unbounded sequence, even allowing unlimited work between reads. -/
theorem fixed_sparse_memory :
    ∃a : Oracle,Sparse a ∧ (∀b : Bool,∀lower : ℕ,∃n>lower,language a (unary n)=b) ∧
      InNP a (language a) ∧ ∀(M : Code) (p : Polynomial ℕ) (lower : ℕ),∃n>lower,
      ∀t,(run M a t (initial M (unary n) [])).control=.halt (language a (unary n)) →
        p.eval n<(tree M t (unary n) []).cost a := by
  obtain ⟨a,fixed,above,verified,hard⟩:=no_read_clock_after 0 (fun _=>false)
  refine ⟨a,?_,?_,verified,hard⟩
  · intro u v len hit seen
    by_cases long : 0<u.length
    · exact above u v long len hit seen
    · rw [fixed u (Nat.le_of_not_gt long)] at hit
      contradiction
  · intro b lower
    let constant : Code:=⟨0,0,fun _ _ _ _=>.done (!b)⟩
    obtain ⟨n,long,budget⟩:=hard constant 0 lower
    refine ⟨n,long,?_⟩
    by_contra mismatch
    have opposite : language a (unary n)=(!b) := by
      cases b <;> cases value : language a (unary n) <;> simp_all
    have halt : (run constant a 1 (initial constant (unary n) [])).control=.halt (language a (unary n)) := by
      rw [opposite]; rfl
    have impossible:=budget 1 halt
    change (0 : Polynomial ℕ).eval n < 0 at impossible
    simp at impossible

end PhysicalPnp.OraclePhysical.Native
