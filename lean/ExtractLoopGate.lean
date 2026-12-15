import ExtractSiteIndex

/-! Each type of local rule is realizable from the SAT table alone.
A sign query at a triple needs just its three positions and truth table. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


variable {N : X → ℕ} {i j k : ∀ x, Fin (N x)}
  {a b c : X → Bit} {g : ∀ x, Gate (Fin (N x))}

structure AtGate (r : X → Env) {N : X → ℕ} (g : ∀ x, Gate (Fin (N x))) : Prop where
  left : Idx r (fun x => (g x).x)
  middle : Idx r (fun x => (g x).y)
  right : Idx r (fun x => (g x).z)
  ok : ∀ {a b c : X → Bit}, Reads r a → Reads r b → Reads r c →
    Knows r (fun x => (g x).test (a x) (b x) (c x))

theorem reads_record (hi : Idx r i) (hj : Idx r j) (hk : Idx r k)
    (ha : Reads r a) (hb : Reads r b) (hc : Reads r c) :
    Reads r (fun x => recording (i x) (j x) (a x) (b x) (c x) (k x)) := by
  apply (((hk.eq hi).choose ha.val ((hk.eq hj).choose hb.val hc.val))).congr
  intro x
  simp [recording,apply_ite ZMod.val]

theorem AtGate.wrong (h : AtGate r g)
    (hi : Idx r i) (hj : Idx r j) (hk : Idx r k)
    (ha : Reads r a) (hb : Reads r b) (hc : Reads r c) :
    Knows r (fun x => (g x).touch (i x) (j x) (k x) ∧
      ¬ (g x).holds (recording (i x) (j x) (a x) (b x) (c x))) := by
  have ht : Knows r (fun x => (g x).touch (i x) (j x) (k x)) := by
    have one (z : ∀ x, Fin (N x)) (hz : Idx r z) : Knows r (fun x =>
        z x = i x ∨ z x = j x ∨ z x = k x) :=
      (hz.eq hi).or ((hz.eq hj).or (hz.eq hk))
    apply ((one _ h.left).and ((one _ h.middle).and (one _ h.right))).congr
    intro x
    unfold Gate.touch
    constructor
    · rintro ⟨hx,hy,hz⟩ u (rfl|rfl|rfl) <;> assumption
    · intro H
      exact ⟨H _ (Or.inl rfl),H _ (Or.inr (Or.inl rfl)),H _ (Or.inr (Or.inr rfl))⟩
  exact ht.and (h.ok (reads_record hi hj h.left ha hb hc)
    (reads_record hi hj h.middle ha hb hc) (reads_record hi hj h.right ha hb hc)).not

namespace AtGate
variable {K : X → ℕ} {s t : ∀ x, Fin (r x).n} {d : ∀ x, Slots (K x)}
  {u : ∀ x, Fin (D (K x))} {v : X → Bit}

def stamped (r : X → Env) (K : X → ℕ) (e : ∀ x, Rule (r x).n (K x)) (x : X) :=
  (gate (r x).matrix (e x)).map (number _ _)

theorem pads (r : X → Env) (K : X → ℕ) : AtGate r (stamped r K (fun _ => .inl ())) := by
  refine ⟨Num.pad _, Num.pad _, Num.pad _,?_⟩
  intro a b c ha hb hc
  exact (ha.eq (.const 0)).and ((hb.eq (.const 0)).and (hc.eq (.const 0)))

theorem start (K : X → ℕ) (hs : Idx r s) :
    AtGate r (stamped r K (fun x => .inr (.inl (s x)))) := by
  refine ⟨Num.pad _,Num.pad _, Num.cell (Has.size r) hs Idx.zero,?_⟩
  intro a b c _ _ hc
  exact hc.eq (.const 0)

theorem step (K : X → ℕ) (hs : Idx r s) (ht : Idx r t) :
    AtGate r (stamped r K (fun x => .inr (.inr (.inl (s x,t x))))) := by
  refine ⟨Num.cell (Has.size r) hs ht.cast, Num.original ht,Num.cell (Has.size r) hs ht.succ,?_⟩
  intro a b c ha hb hc
  exact hc.eq (((ha.eq (.const 1)).or (Has.input s t hs.val ht.val hb)).bit)

theorem accept (K : X → ℕ) (hs : Idx r s) :
    AtGate r (stamped r K (fun x => .inr (.inr (.inr (.inl (s x)))))) := by
  refine ⟨Num.pad _,Num.pad _, Num.cell (Has.size r) hs (Idx.last (Has.size _)),?_⟩
  intro a b c _ _ hc
  exact hc.eq (.const 1)

theorem base (hK : Has r K) (hd : Address r d) (hu : Idx r u) :
    AtGate r (stamped r K (fun x => .inr (.inr (.inr (.inr (.inl (d x,u x))))))) := by
  refine ⟨Num.pad _,Num.pad _,Num.stage (Has.size r) hK hd Idx.zero hu,?_⟩
  intro a b c _ _ hc
  exact hc.eq (((hu.val.mod hd.modulus).eq hd.b.val).bit)

theorem rem (hK : Has r K) (hd : Address r d) (hs : Idx r s)
    (hu : Idx r u) (hv : Reads r v) :
    AtGate r (stamped r K (fun x =>
      .inr (.inr (.inr (.inr (.inr (.inl (d x,s x,u x,v x)))))))) := by
  refine ⟨Num.original hs, Num.stage (Has.size r) hK hd hs.cast (hd.next hu hv),
    Num.stage (Has.size r) hK hd hs.succ hu,?_⟩
  intro a b c ha hb hc
  exact (ha.eq hv).imp (hc.eq hb)

theorem payload (hK : Has r K) (hd : Address r d) (hs : Idx r s) :
    AtGate r (stamped r K (fun x =>
      .inr (.inr (.inr (.inr (.inr (.inr (d x,s x)))))))) := by
  refine ⟨Num.stage (Has.size r) hK hd (Idx.last (Has.size r)) Idx.zero,
    Num.original hs, Num.data (Has.size r) hK hd hs,?_⟩
  intro a b c ha hb hc
  exact hc.eq (ha.mul hb)

#print axioms rem
end AtGate

theorem ExistsBit {p : X → Bit → Prop} (h : Knows (bind r (fun _ => 2))
    (fun y => p y.1 y.2)) : Knows r (fun x => ∃ b, p x b) :=
  (Has.const 2).ex (f := fun x (i : Fin 2) => p x i) h

theorem ExistsUnit {p : X → Unit → Prop} (h : Knows r (fun x => p x ())) :
    Knows r (fun x => ∃ a, p x a) := h.congr (fun _ => ⟨fun h => ⟨(),h⟩,fun ⟨(),h⟩ => h⟩)

theorem bitArg : Reads (bind r (fun _ => 2)) (fun y => y.2) := Has.arg r (fun _ => 2)

set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 650000 in
theorem active_table {K : X → ℕ} (hK : Has r K)
    {i j k : ∀ x, Fin (count (r x).n (K x))}
    (hi : Idx r i) (hj : Idx r j) (hk : Idx r k)
    (ha : Reads r a) (hb : Reads r b) (hc : Reads r c) :
    Knows r (fun x => active (r x).matrix (K x) (i x) (j x) (k x) (a x) (b x) (c x)) := by
  unfold active sorted body compile
  have hd := ((hi.eq hj).not).and ((hi.eq hk).not.and (hj.eq hk).not)
  refine (hi.lt hj).and ((hj.lt hk).and (hd.and ?_))
  simp only [Rule,Sum.exists,Slots,Addr,Prod.exists]
  refine Knows.or ?_ (Knows.or ?_ (Knows.or ?_ (Knows.or ?_
    (Knows.or ?_ (Knows.or ?_ ?_)))))
  · exact ExistsUnit ((AtGate.pads r K).wrong hi hj hk ha hb hc)
  · apply (Has.size r).ex
    exact (AtGate.start _ Idx.arg).wrong hi.up hj.up hk.up ha.up hb.up hc.up
  · apply (Has.size r).ex
    apply (Has.size _).ex
    exact (AtGate.step _ Idx.arg.up Idx.arg).wrong hi.up.up hj.up.up hk.up.up
      ha.up.up hb.up.up hc.up.up
  · apply (Has.size r).ex
    exact (AtGate.accept _ Idx.arg).wrong hi.up hj.up hk.up ha.up hb.up hc.up
  · apply hK.D.ex
    apply hK.D.up.ex
    apply hK.D.up.up.ex
    exact (AtGate.base hK.up.up.up ⟨Idx.arg.up.up,Idx.arg.up⟩ Idx.arg).wrong
      hi.up.up.up hj.up.up.up hk.up.up.up ha.up.up.up hb.up.up.up hc.up.up.up
  · apply hK.D.ex
    apply hK.D.up.ex
    apply (Has.size _).ex
    apply hK.D.up.up.up.ex
    apply ExistsBit
    exact (AtGate.rem hK.up.up.up.up.up ⟨Idx.arg.up.up.up.up,Idx.arg.up.up.up⟩ Idx.arg.up.up
      Idx.arg.up bitArg).wrong hi.up.up.up.up.up hj.up.up.up.up.up hk.up.up.up.up.up
      ha.up.up.up.up.up hb.up.up.up.up.up hc.up.up.up.up.up
  · apply hK.D.ex
    apply hK.D.up.ex
    apply (Has.size _).ex
    exact (AtGate.payload hK.up.up.up ⟨Idx.arg.up.up,Idx.arg.up⟩ Idx.arg).wrong
      hi.up.up.up hj.up.up.up hk.up.up.up ha.up.up.up hb.up.up.up hc.up.up.up

#print axioms active_table

end Loop
end
end PublicExtraction
