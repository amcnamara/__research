import CompactFusionMasks

namespace CompactFusion.Active

variable {J I : Type*}
abbrev BitString (J : Type*) := J → Bool
variable (Y : BitString J → Prop) (x : BitString J)

def Pairs : Prop := ∀ i j, ∃ y, Y y ∧ y i = x i ∧ y j = x j

/-- Does every input column of x occur among the negative rows in the trace? -/
def Projects (g : BitString J → Prop) : Prop :=
  ∀ i, ∃ y, Y y ∧ g y ∧ y i = x i

/-- All 2-literal restrictions at x extend negatively. -/
def maximal [Nonempty J] (pos : ¬ Y x) : Witness (BitString J) where
  x := x
  neg := Y
  excludes := pos
  accepts := Projects Y x
  empty := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty J›
    obtain ⟨_,_,e,_⟩ := h i
    exact e
  up := by
    intro p q inc h j
    obtain ⟨y,hy,hp,hi⟩ := h j
    exact ⟨y,hy,inc y hy hp,hi⟩

theorem exact_literals (hp : Pairs Y x) (i : J) (b : Bool) :
    Projects Y x (fun z => z i = b) ↔ x i = b := by
  constructor
  · intro h
    obtain ⟨_,_,hb,hi⟩ := h i
    exact hi.symm.trans hb
  · rintro rfl j
    exact hp i j

/-- Every exactly consistent semi-filter is contained in this one. -/
theorem greatest (F : Witness (BitString J))
    (opp : ∀ i, ¬ F.accepts (fun z => z i ≠ F.x i))
    {g : BitString J → Prop} (yes : F.accepts g) : Projects F.neg F.x g := by
  intro i
  by_contra miss
  exact opp i (F.up (fun y hy hg e => miss ⟨y,hy,hg,e⟩) yes)

/-- These two flags per input coordinate are constants fixed by g and Y.
They do not depend on the positive input or on any other gate. -/
def blocked (g : BitString J → Prop) (i : J) (b : Bool) : Prop :=
  ∀ y, Y y → g y → y i ≠ b

def selector (g : BitString J → Prop) (z : BitString J) : Prop :=
  g z ∧ ∃ i, blocked Y g i (z i)

theorem one_sided (g : BitString J → Prop) :
    ∀ y, Y y → ¬ selector Y g y := by
  rintro y hy ⟨gy,i,hb⟩
  exact hb y hy gy rfl

theorem captures [Nonempty J] (pos : ¬ Y x) (D : DAG I (BitString J)) (g : I)
    (yes : D.val g x) (loss : Loss D (maximal Y x pos) g) :
    selector Y (D.val g) x := by
  obtain ⟨_,_,_,_,_,no⟩ := loss
  refine ⟨yes, ?_⟩
  by_contra absent
  apply no
  change Projects Y x (D.val g)
  intro i
  by_contra miss
  exact absent ⟨i,fun y h a m => miss ⟨y,h,a,m⟩⟩


theorem exposed {Z : Type*} (F : Witness Z) (D : DAG I Z)
    (g t : Z → Prop) {l r o : I} (gate : D.node o = .meet l r)
    (left : ∀ z, D.val l z ↔ (g z ∨ t z))
    (right : ∀ z, D.val r z ↔ (g z ∨ ¬ t z))
    (valid : ∀ y, F.neg y → ¬ g y)
    (both : F.accepts t ∧ F.accepts (fun z => ¬ t z)) :
    (D.val o F.x ∧ Loss D F o) ↔ g F.x := by
  have same (z : Z) : D.val o z ↔ g z := by
    rw [(D.andGate gate).2.2 z,left z,right z]
    constructor
    · rintro ⟨hg|ht,hg'|ht'⟩
      · exact hg
      · exact hg
      · exact hg'
      · exact False.elim (ht' ht)
    · exact fun h => ⟨Or.inl h,Or.inl h⟩
  refine ⟨fun h => (same _).mp h.1, fun h => ⟨(same _).mpr h, l,r,gate,?_,?_,?_⟩⟩
  · exact F.up (fun z _ hz => (left z).mpr (Or.inr hz)) both.1
  · exact F.up (fun z _ hz => (right z).mpr (Or.inr hz)) both.2
  · intro pay
    exact F.empty (F.up (fun z hz gz => valid z hz ((same z).mp gz)) pay)

/-- A partition of the negatives with both signs in both cells in
each input column exposes every one-sided gate at the single top AND. -/
theorem sharp [Nonempty J] (pos : ¬ Y x)
    (D : DAG I (BitString J)) (g t : BitString J → Prop)
    {l r o : I} (gate : D.node o = .meet l r)
    (left : ∀ z, D.val l z ↔ (g z ∨ t z))
    (right : ∀ z, D.val r z ↔ (g z ∨ ¬ t z))
    (valid : ∀ y, Y y → ¬ g y)
    (split : ∀ i b, ∃ a c, (Y a ∧ t a ∧ a i = b) ∧ (Y c ∧ ¬ t c ∧ c i = b)) :
    (D.val o x ∧ Loss D (maximal Y x pos) o) ↔ g x := by
  apply exposed (maximal Y x pos) D g t gate left right valid
  constructor
  · intro i
    obtain ⟨a,_,e,_⟩ := split i (x i)
    exact ⟨a,e⟩
  · intro i
    obtain ⟨_,c,_,e⟩ := split i (x i)
    exact ⟨c,e⟩

#print axioms CompactFusion.Active.exact_literals
#print axioms CompactFusion.Active.greatest
#print axioms CompactFusion.Active.captures
#print axioms CompactFusion.Active.one_sided
#print axioms CompactFusion.Active.exposed
#print axioms CompactFusion.Active.sharp

end CompactFusion.Active
