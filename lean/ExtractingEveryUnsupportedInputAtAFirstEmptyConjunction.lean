import TwoTestsForSupportingACertificate

namespace CompactFusion.ProofTree

variable {I Z : Type*} {D : DAG I Z} {Y : Z → Prop} {x : Z} {g : I}
  {R : I → Prop}

/-- The new disjunction on the two *recomputed* children. Only the
selected empty-trace meets can contribute. -/
def Exposed (D : DAG I Z) (Y : Z → Prop) (R : I → Prop) (x : Z) : Prop :=
  ∃ i a b, R i ∧ D.node i = .meet a b ∧ ¬somewhere Y (D.val i) ∧
    Live D Y a x ∧ Live D Y b x

theorem Exposed.sound (z : Exposed D Y R x) : ¬ Y x := by
  obtain ⟨i,a,b,_,e,no,l,r⟩ := z
  exact fun hy => no ⟨x,hy,((D.andGate e).2.2 x).mpr ⟨l.value,r.value⟩⟩

/-- At a selected AND, either follow both children or one child known
to have empty trace. At OR follow both. Reachability can be shared. -/
structure Descent (D : DAG I Z) (Y : Z → Prop) (R : I → Prop) : Prop where
  meet : ∀ i a b, R i → D.node i = .meet a b →
    (R a ∧ R b) ∨ (R a ∧ ¬ somewhere Y (D.val a)) ∨ (R b ∧ ¬ somewhere Y (D.val b))
  join : ∀ i a b, R i → D.node i = .join a b → R a ∧ R b

theorem Descent.or_live (route : Descent D Y R)
    (source : ∀ i, R i → D.node i = .source → D.val i x → somewhere Y (D.val i))
    (miss : ¬ Exposed D Y R x) (rg : R g) (hg : D.val g x) :
    Live D Y g x := by
  suffices aux : ∀ n i, D.depth i < n → R i → D.val i x → Live D Y i x from
    aux (D.depth g + 1) g (Nat.lt_succ_self _) rg hg
  intro n
  induction n with
  | zero => intro i d; omega
  | succ n ih =>
    intro i bound ri yes
    cases op : D.node i with
    | source => exact .source op yes (source i ri op yes)
    | meet a b =>
      obtain ⟨pa,pb,gate⟩ := D.andGate op
      obtain ⟨ha,hb⟩ := (gate x).mp yes
      have l := fun h => ih a (by omega) h ha
      have r := fun h => ih b (by omega) h hb
      rcases route.meet i a b ri op with pair|dead|dead
      · have present : somewhere Y (D.val i) := by
          by_contra absent
          exact miss ⟨i,a,b,ri,op,absent,l pair.1,r pair.2⟩
        exact .meet op present (l pair.1) (r pair.2)
      · exact False.elim (dead.2 (l dead.1).kept)
      · exact False.elim (dead.2 (r dead.1).kept)
    | join a b =>
      obtain ⟨pa,pb,gate⟩ := D.orGate op
      obtain ⟨ra,rb⟩ := route.join i a b ri op
      rcases (gate x).mp yes with ha|hb
      · have l := ih a (by omega) ra ha
        obtain ⟨y,hy,hit⟩ := l.kept
        exact .fst op ⟨y,hy,(gate y).mpr (.inl hit)⟩ l
      · have r := ih b (by omega) rb hb
        obtain ⟨y,hy,hit⟩ := r.kept
        exact .snd op ⟨y,hy,(gate y).mpr (.inr hit)⟩ r

theorem Descent.exact (route : Descent D Y R)
    (source : ∀ i, R i → D.node i = .source → D.val i x → somewhere Y (D.val i))
    (rg : R g) (cover : ¬ Y x → D.val g x)
    (noGood : ¬ Y x → ¬ Live D Y g x) :
    Exposed D Y R x ↔ ¬ Y x := by
  refine ⟨Exposed.sound, fun pos => ?_⟩
  by_contra miss
  exact noGood pos (route.or_live source miss rg (cover pos))

#print axioms Exposed.sound
#print axioms Descent.or_live
#print axioms Descent.exact

end CompactFusion.ProofTree
