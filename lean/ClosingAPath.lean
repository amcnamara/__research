/- Untwisted signs on active sites. A word on each ordered path is
   monotone, and a prohibition refers to an extreme realizing the hit.
   Guards and signs are treated separately. -/
namespace ClosingAPath

def Full {V : Type} (A : (V → Bool) → Prop) (i j : V) :=
  ∀ a b, ∃ x, A x ∧ x i = a ∧ x j = b

structure Layout (V P : Type) where
  owner : P → V
  pos : P → Nat
  lo : V → P
  hi : V → P
  left : ∀ i, owner (lo i) = i
  right : ∀ i, owner (hi i) = i
  low : ∀ p, pos (lo (owner p)) ≤ pos p
  high : ∀ p, pos p ≤ pos (hi (owner p))

variable {V P : Type} (L : Layout V P)
abbrev Bars (V : Type) := V → V → Bool → Bool → Prop

def Avoid (B : Bars V) (x : V → Bool) :=
  ∀ i j a b, B i j a b → x i = a → x j = b → False

def Rise (y : P → Bool) :=
  ∀ p q, L.owner p = L.owner q → L.pos p ≤ L.pos q → y p = true → y q = true

def endAt (i : V) (a : Bool) := if a then L.hi i else L.lo i

def Relax (B : Bars V) (y : P → Bool) :=
  Rise L y ∧ ∀ i j a b, B i j a b → y (endAt L i a) = a → y (endAt L j b) = b → False

theorem extreme {y : P → Bool} (h : Rise L y) (p : P) (a : Bool)
    (hp : y p = a) : y (endAt L (L.owner p) a) = a := by
  cases a with
  | true => exact h p _ (L.right _).symm (L.high p) hp
  | false =>
    change y (L.lo (L.owner p)) = false
    cases he : y (L.lo (L.owner p)) with
    | false => rfl
    | true => have := h _ p (L.left _) (L.low p) he; simp [hp] at this

theorem choose {B : Bars V} {y : P → Bool} (h : Relax L B y)
    (f : V → P) (owns : ∀ i, L.owner (f i) = i) :
    Avoid B (y ∘ f) := by
  intro i j a b hit p q
  have u := extreme L h.1 (f i) a p
  have v := extreme L h.1 (f j) b q
  rw [owns] at u v
  exact h.2 i j a b hit u v

theorem copy {B : Bars V} {x : V → Bool} (ok : Avoid B x) :
    Relax L B (x ∘ L.owner) := by
  constructor
  · intro p q e _ h
    simpa [e] using h
  · have own : ∀ i a, L.owner (endAt L i a) = i := by
      intro i a
      cases a
      · exact L.left i
      · exact L.right i
    simpa [Function.comp_def, own, Avoid] using ok

theorem project (B : Bars V) (p q : P) :
    Full (Relax L B) p q ↔ Full (Avoid B) (L.owner p) (L.owner q) := by
  classical
  constructor
  · intro full
    have ne : L.owner p ≠ L.owner q := by
      intro he
      rcases Nat.le_total (L.pos p) (L.pos q) with e|e
      · obtain ⟨y,h,hp,hq⟩ := full true false
        have := h.1 _ _ he e hp
        simp [hq] at this
      · obtain ⟨y,h,hp,hq⟩ := full false true
        have := h.1 _ _ he.symm e hq
        simp [hp] at this
    let f := fun i => if i = L.owner p then p else if i = L.owner q then q else L.lo i
    have own : ∀ i, L.owner (f i) = i := by
      intro i
      simp only [f]
      split
      · exact Eq.symm (by assumption)
      · split
        · exact Eq.symm (by assumption)
        · exact L.left i
    intro a b
    obtain ⟨y,h,hp,hq⟩ := full a b
    exact ⟨_, choose L h f own, by simp [f,hp], by simp [f,hq,Ne.symm ne]⟩
  · intro full a b
    obtain ⟨x,h,hp,hq⟩ := full a b
    exact ⟨_, copy L h, hp, hq⟩

def Locked (y : P → Bool) := ∀ i, y (L.lo i) = true ∨ y (L.hi i) = false

theorem constant {y : P → Bool} (h : Rise L y) (lock : Locked L y) :
    (y ∘ L.lo) ∘ L.owner = y := by
  funext p
  change y (L.lo (L.owner p)) = y p
  cases hp : y p with
  | false => exact extreme L h p false hp
  | true =>
    rcases lock (L.owner p) with lo|hi
    · exact lo
    · have := h p _ (L.right _).symm (L.high p) hp
      simp [hi] at this

/-- Any two positions selected by the reader, including interior copies.
    A target condition may be any predicate on the logical word. -/
theorem survives (B : Bars V) (F : (V → Bool) → Prop) (p q : P) (a b : Bool) :
    (∃ y, Relax L B y ∧ Locked L y ∧ F (y ∘ L.lo) ∧ ¬(y p = a ∧ y q = b)) ↔
    (∃ x, Avoid B x ∧ F x ∧ ¬(x (L.owner p) = a ∧ x (L.owner q) = b)) := by
  constructor
  · rintro ⟨y,h,k,hf,good⟩
    refine ⟨_,choose L h L.lo L.left,hf,?_⟩
    have eq := constant L h.1 k
    change ¬(((y ∘ L.lo) ∘ L.owner) p = a ∧ ((y ∘ L.lo) ∘ L.owner) q = b)
    rw [eq]
    exact good
  · rintro ⟨x,h,hf,good⟩
    refine ⟨_,copy L h,?_,?_,good⟩
    · intro i
      cases hx : x i <;> simp [L.left,L.right,hx]
    · have eq : x ∘ L.owner ∘ L.lo = x := by funext i; simp [L.left]
      change F (x ∘ L.owner ∘ L.lo)
      rw [eq]; exact hf

/-- A spare bit differs from its final setting only on one designated
    main pattern. The two implications to that pattern are separate. -/
def Guards {G : Type} (want : G → Bool) (left right : G → Prop) (x : G → Bool) :=
  ∀ g, (x g ≠ want g → left g) ∧ (x g ≠ want g → right g)

theorem settle {G : Type} {want x : G → Bool} {left right : G → Prop}
    (valid : Guards want left right x)
    (gone : ∀ g, left g → right g → False) : x = want := by
  funext g
  by_cases eq : x g = want g
  · exact eq
  · exact False.elim (gone g ((valid g).1 eq) ((valid g).2 eq))

/-- Choose the unused guards of a currently realized pattern as slots.
    They encode arbitrary binary strings, preserving all pinned guards. -/
theorem reserve {G : Type} {k : Nat} {want x : G → Bool} {left right : G → Prop}
    (valid : Guards want left right x)
    (pin : G → Prop) (slot : Fin k → G)
    (inj : ∀ i j, slot i = slot j → i = j)
    (live : ∀ i, left (slot i) ∧ right (slot i) ∧ ¬ pin (slot i)) :
    ∃ lift : (Fin k → Bool) → G → Bool,
      (∀ z, Guards want left right (lift z)) ∧
      (∀ z g, pin g → lift z g = x g) ∧
      (∀ z i, lift z (slot i) = z i) := by
  classical
  let lift := fun z : Fin k → Bool => fun g =>
    if h : ∃ i, slot i = g then z h.choose else x g
  refine ⟨lift, ?_, ?_, ?_⟩
  · intro z g
    by_cases h : ∃ i, slot i = g
    · obtain ⟨i,rfl⟩ := h
      exact ⟨fun _ => (live i).1, fun _ => (live i).2.1⟩
    · simpa only [lift,dif_neg h] using valid g
  · intro z g hg
    have miss : ¬∃ i, slot i = g := by
      rintro ⟨i,rfl⟩
      exact (live i).2.2 hg
    simp [lift,miss]
  · intro z i
    have h : ∃ j, slot j = slot i := ⟨i,rfl⟩
    simpa only [lift,dif_pos h] using congrArg z (inj h.choose i h.choose_spec)

#print axioms settle
#print axioms reserve

#print axioms extreme
#print axioms choose
#print axioms copy
#print axioms project
#print axioms constant
#print axioms survives
end ClosingAPath
