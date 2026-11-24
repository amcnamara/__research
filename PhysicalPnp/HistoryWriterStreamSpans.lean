import PhysicalPnp.HistoryWriterStreamBounds

/-! A compositional stream of three-bit records over named half-open
intervals. Each interval has independent named lower and upper cursors. -/
namespace PhysicalPnp.HistoryWriter.Stream.Spans

structure Span (A : Type) where
  low : A
  high : A
  separate : low≠high
  tag : Bool×Bool×Bool

def packet (s : Span A) : Word := [s.tag.1,s.tag.2.1,s.tag.2.2]

def copies (w : Word) : ℕ→Word | 0=>[] | n+1=>w++copies w n

def remaining (s : Span A) (b : Bank A) := b.reg s.high-b.reg s.low

def ending [DecidableEq A] (s : Span A) (b : Bank A) : Bank A :=
  ⟨Function.update b.reg s.low (max (b.reg s.low) (b.reg s.high)),
    b.out++copies (packet s) (remaining s b)⟩

inductive State | test | one | two | three deriving Fintype

def graph (s : Span A) : Graph A State
  | .test=>.point s.low (fun v=>if v.right (some s.high) then .bump (some .one) else .stay none)
  | .one=>.emit s.tag.1 (some .two)
  | .two=>.emit s.tag.2.1 (some .three)
  | .three=>.emit s.tag.2.2 (some .test)

private theorem span_run [DecidableEq A] (s : Span A) (x : Word) (b : Bank A) (k : ℕ) (width : remaining s b=k) :
    Path (graph s) x (some .test) b (4*k+1) none (ending s b) := by
  induction k generalizing b with
  | zero =>
    have h : b.reg s.high≤b.reg s.low := by dsimp [remaining] at width; omega
    rw [show ending s b=b by cases b; simp only [ending,width,copies,max_eq_left h,
      Function.update_eq_self,List.append_nil]]
    apply Path.step
    simp only [graph,next,view,at_,decide_eq_true_eq,if_neg (not_lt.mpr h)]
    exact .nil _ _
  | succ k ih =>
    let v:=b.reg s.low
    let c : Bank A:=⟨Function.update b.reg s.low (v+1),b.out++packet s⟩
    have near : b.reg s.low<b.reg s.high := by dsimp [remaining] at width; omega
    have first : Path (graph s) x (some .test) b 4 (some .test) c := by
      apply Path.step
      simp only [graph,next,view,at_,decide_eq_true_eq,if_pos near]
      iterate 3 apply Path.step
      simpa only [graph,next,c,v,packet,push,set,List.append_assoc,List.singleton_append] using
        (Path.nil (G:=graph s) (x:=x) (some .test) c)
    have hi : c.reg s.high=b.reg s.high := by simp [c,Function.update_of_ne s.separate.symm]
    have lo : c.reg s.low=v+1 := by simp [c]
    have wd : remaining s c=k := by
      rw [remaining,hi,lo]
      dsimp [remaining] at width
      dsimp [v]; omega
    have same : ending s c=ending s b := by
      simp only [ending,hi,lo,wd,width,copies,show max v (b.reg s.high)=b.reg s.high from max_eq_right near.le,
        max_eq_right (show v+1≤b.reg s.high by dsimp [v]; omega)]
      simp only [c,Function.update_idem,List.append_assoc,max_eq_right near.le]
    have join := first.append (ih c wd)
    rw [same] at join
    simpa only [show 4+(4*k+1)=4*(k+1)+1 by omega] using join

structure Chain (A : Type) where
  Q : Type
  [finiteQ : Fintype Q]
  code : Graph A Q
  start : Option Q

def chain : List (Span A)→Chain A
  | []=>⟨Empty,Empty.elim,none⟩
  | s::ss=>
    let c:=chain ss
    letI:=c.finiteQ
    {Q:=State⊕c.Q,code:=Compose.seq (graph s) c.code c.start,start:=some (.inl .test)}

def ticks [DecidableEq A] : List (Span A)→Bank A→ℕ
  | [],_=>0
  | s::ss,b=>4*remaining s b+1+ticks ss (ending s b)

def result [DecidableEq A] (ss : List (Span A)) (b : Bank A) := ss.foldl (fun c s=>ending s c) b

theorem emits [DecidableEq A] (ss : List (Span A)) (x : Word) (b : Bank A) :
    Path (chain ss).code x (chain ss).start b (ticks ss b) none (result ss b) := by
  induction ss generalizing b with
  | nil=>exact .nil _ _
  | cons s ss ih=>
    exact Compose.seq_paths (span_run s x b (remaining s b) rfl) (ih _)

end PhysicalPnp.HistoryWriter.Stream.Spans
