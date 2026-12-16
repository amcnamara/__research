import FollowingOneOwnerThroughCopiedSlots

/-!
A family of paths may be stopped at a predicate on names. The two
families may stop at completely different places. Order at the middle
input alone suffices to recover the answer at that input.
-/

namespace CompactFusion.DAG

variable {I Z : Type*} (D : DAG I Z)

inductive Reaches (S : I → Prop) : I → Prop
| first {a} (pos : S a) : Reaches S a
| step {a b} (p : Reaches S a) (wire : D.Uses a b) : Reaches S b

/-- Stopping at the cut deletes incoming wires there. Sources at the
cut itself already count as intercepted. -/
def Intercepts (S cut : I → Prop) (out : I) : Prop :=
  ¬ (D.stopAt cut).Reaches (fun i => S i ∧ ¬cut i) out

variable {D} {g h k : I} {S T C A : I → Prop} {x y : Z}

theorem reached (source : D.From S x y) (on : D.val g x) (off : ¬ D.val g y) :
    D.Reaches S g := by
  suffices aux : ∀ n i, D.depth i < n → D.val i x → ¬ D.val i y → D.Reaches S i from
    aux _ _ (Nat.lt_succ_self _) on off
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i bound up down
    cases op : D.node i with
    | source => exact .first (source i op up down)
    | meet a b =>
      obtain ⟨da,db,eq⟩ := D.andGate op
      obtain ⟨ha,hb⟩ := (eq x).mp up
      by_cases va : D.val a y
      · have vb : ¬ D.val b y := fun t => down ((eq y).mpr ⟨va,t⟩)
        exact .step (ih b (by omega) hb vb) ⟨a,.inr (.inl op)⟩
      · exact .step (ih a (by omega) ha va) ⟨b,.inl op⟩
    | join a b =>
      obtain ⟨da,db,eq⟩ := D.orGate op
      rcases (eq x).mp up with ha|hb
      · have va : ¬ D.val a y := fun t => down ((eq y).mpr (.inl t))
        exact .step (ih a (by omega) ha va) ⟨b,.inr (.inr (.inl op))⟩
      · have vb : ¬ D.val b y := fun t => down ((eq y).mpr (.inr t))
        exact .step (ih b (by omega) hb vb) ⟨a,.inr (.inr (.inr op))⟩

theorem intercepted (src : D.From S x y) (sep : D.Intercepts S C g)
    (on : D.val g x) (off : ¬ D.val g y) :
    ∃ a, C a ∧ D.val a x ∧ ¬ D.val a y := by
  classical
  by_contra miss
  apply sep
  suffices ch : (D.stopAt C).From (fun i => S i ∧ ¬ C i) x y from
    reached ch on off
  intro i ht up down
  have n : ¬ C i := fun c => miss ⟨i,c,up,down⟩
  have raw : D.node i = .source := by simpa [stopAt, n] using ht
  exact ⟨src i raw up down,n⟩

/-- In the SAT application z has bits i=0, j=1. The low test drops j.
The high test drops i. At z require every low cut name to imply h, h to
imply k, and k to imply every high cut name. -/
structure Ordered (D : DAG I Z) (g h k : I) (z : Z) : Prop where
  low : ∃ (lo : Z) (S C : I → Prop), ¬ D.val g lo ∧ D.From S z lo ∧
    D.Intercepts S C g ∧ ∀ i, C i → D.val i z → D.val h z
  middle : D.val h z → D.val k z
  high : ∃ (hi : Z) (T A : I → Prop), D.val g hi ∧ D.From T hi z ∧
    D.Intercepts T A g ∧ ∀ i, A i → D.val k z → D.val i z

theorem Ordered.read (cert : D.Ordered g h k x) :
    (D.val h x ↔ D.val g x) ∧ (D.val k x ↔ D.val g x) := by
  have push : D.val g x → D.val h x := by
    intro a
    obtain ⟨_,_,_,off,src,sep,send⟩ := cert.low
    obtain ⟨i,c,v,_⟩ := intercepted src sep a off
    exact send i c v
  have pull : D.val k x → D.val g x := by
    intro b
    obtain ⟨_,_,_,on,src,sep,send⟩ := cert.high
    by_contra bad
    obtain ⟨i,c,_,v⟩ := intercepted src sep on bad
    exact v (send i c b)
  exact ⟨⟨fun a => pull (cert.middle a), push⟩,
    ⟨pull, fun a => cert.middle (push a)⟩⟩

/-- A new change at the middle input must reach both designated names,
even if a different intercepting family is used in the two tests. -/
theorem Ordered.both (u : D.Ordered g h k x) (v : D.Ordered g h k y)
    (src : D.From S x y) (on : D.val g x) (off : ¬ D.val g y) :
    D.Reaches S h ∧ D.Reaches S k := by
  obtain ⟨p,q⟩ := u.read
  obtain ⟨r,t⟩ := v.read
  exact ⟨reached src (p.mpr on) (mt r.mp off), reached src (q.mpr on) (mt t.mp off)⟩

/-- A usual positive dominator is a singleton cut. -/
theorem single_cut (drop : ¬ D.Avoid S k g) : D.Intercepts S (· = k) g := by
  classical
  intro path
  apply drop
  clear drop
  induction path with
  | first h => exact .start h.1 h.2
  | @step a b _ use ih =>
    have n : b ≠ k := by
      intro eq
      obtain ⟨_,u⟩ := use
      simp [stopAt,eq] at u
    have w : D.Uses a b := by simpa [Uses, stopAt,n] using use
    exact .step ih w n

end CompactFusion.DAG

#print axioms CompactFusion.DAG.Ordered.read
#print axioms CompactFusion.DAG.Ordered.both
#print axioms CompactFusion.DAG.single_cut
