import TwoTestsForSupportingACertificate

namespace CompactFusion.ProofTree

variable {I Z : Type*} {D : DAG I Z} {Y H : Z → Prop} {pos : I → Prop}

/-- On a fixed set of inputs keep positive sources and the usual gate
operations. Any gate, including a source, may also be accepted directly
if the original supported computation always holds there. This gives
one monotone evaluation per cell with no payment per bypassed gate. -/
inductive Reduced (D : DAG I Z) (Y H : Z → Prop) (pos : I → Prop)
    (z : Z) : I → Prop
  | held {i} : (∀ u, H u → Live D Y i u) → Reduced D Y H pos z i
  | input {i} : D.node i = .source → pos i → D.val i z → Reduced D Y H pos z i
  | both {i j k} : D.node i = .meet j k → Reduced D Y H pos z j →
      Reduced D Y H pos z k → Reduced D Y H pos z i
  | left {i j k} : D.node i = .join j k → Reduced D Y H pos z j → Reduced D Y H pos z i
  | right {i j k} : D.node i = .join j k → Reduced D Y H pos z k → Reduced D Y H pos z i

variable {x y : Z} {g : I}

theorem Reduced.value (e : Reduced D Y H pos y g) (hy : H y) : D.val g y := by
  induction e with
  | held t => exact (t y hy).value
  | input _ _ t => exact t
  | both h _ _ l r => exact ((D.andGate h).2.2 _).mpr ⟨l,r⟩
  | left h _ l => exact ((D.orGate h).2.2 _).mpr (.inl l)
  | right h _ r => exact ((D.orGate h).2.2 _).mpr (.inr r)

theorem Reduced.mono (e : Reduced D Y H pos y g)
    (up : ∀ i, D.node i = .source → pos i → D.val i y → D.val i x) :
    Reduced D Y H pos x g := by
  induction e with
  | held t => exact .held t
  | input h p t => exact .input h p (up _ h p t)
  | both h _ _ l r => exact .both h l r
  | left h _ l => exact .left h l
  | right h _ r => exact .right h r

/-- The single original negative pays for all ordinary gates on this
part of the proof. Bypassed names can resume different proofs at x. -/
theorem Reduced.transfer (e : Reduced D Y H pos y g)
    (hx : H x) (hy : H y) (neg : Y y)
    (up : ∀ i, D.node i = .source → pos i → D.val i y → D.val i x) :
    Live D Y g x := by
  induction e with
  | held t => exact t x hx
  | input h p t => exact .source h (up _ h p t) ⟨y,neg,t⟩
  | both h a b l r =>
    exact .meet h ⟨y,neg,(Reduced.both h a b).value hy⟩ l r
  | left h a l => exact .fst h ⟨y,neg,(Reduced.left h a).value hy⟩ l
  | right h a r => exact .snd h ⟨y,neg,(Reduced.right h a).value hy⟩ r

/-- Even the singleton cell is allowed. All nonpositive true sources
must be supported, as they are for literals in the full SAT catalogue. -/
theorem singleton_cell
    (ok : ∀ i, D.node i = .source → ¬ pos i → D.val i x → somewhere Y (D.val i))
    (hit : D.val g x) : Reduced D Y (fun z => z = x) pos x g := by
  classical
  have cert : Cert D x (fun _ => True) g := preserve (fun _ _ => trivial) g hit
  clear hit
  induction cert with
  | @source i h v _ =>
    by_cases p : pos i
    · exact .input h p v
    · apply Reduced.held
      rintro z rfl
      exact .source h v (ok i h p v)
  | meet h _ _ _ l r => exact .both h l r
  | fst h _ _ l => exact .left h l
  | snd h _ _ r => exact .right h r

#print axioms Reduced.mono
#print axioms Reduced.transfer
#print axioms singleton_cell

end CompactFusion.ProofTree
