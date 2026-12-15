import CompactFusionMasks

namespace CompactFusion.Pairs

variable {Z I K : Type*} (Y : Z → Prop) (x : Z) (P : I → Z → Prop)

/-- A pair may repeat a feature, accounting for a one-literal term. -/
def Joint := ∀ i j, ∃ y, Y y ∧ (P i y ↔ P i x) ∧ (P j y ↔ P j x)

def Opposite (i : I) (z : Z) : Prop := ¬ (P i z ↔ P i x)

def generated (pos : ¬ Y x) (ok : Joint Y x P) : Witness Z where
  x := x
  neg := Y
  excludes := pos
  accepts g := ∃ i, ∀ y, Y y → (P i y ↔ P i x) → g y
  empty := by
    rintro ⟨i,h⟩
    obtain ⟨y,e,a,_⟩ := ok i i
    exact h y e a
  up := by
    rintro p q l ⟨i,h⟩
    exact ⟨i,fun y e a => l y e (h y e a)⟩

theorem exact_match (pos : ¬ Y x) (ok : Joint Y x P) (i : I) :
    (generated Y x P pos ok).accepts (fun y => P i y ↔ P i x) ∧
    ¬ (generated Y x P pos ok).accepts (Opposite x P i) := by
  refine ⟨⟨i, fun _ _ e => e⟩, ?_⟩
  rintro ⟨j,h⟩
  obtain ⟨y,e,a,b⟩ := ok i j
  exact h y e b a

theorem exact_value (pos : ¬ Y x) (ok : Joint Y x P) (i : I) :
    (generated Y x P pos ok).accepts (P i) ↔ P i x := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨y,e,a,b⟩ := ok i j
    exact a.mp (h y e b)
  · exact fun hx => ⟨i, fun _ _ eq => eq.mpr hx⟩

/-- Matching every pair from a DAG includes the AND outputs, even on
a circuit which makes the wrong decision on x. -/
theorem survives (D : DAG I Z) (pos : ¬ Y x) (ok : Joint Y x D.val) (g : I) :
    ¬ Loss D (generated Y x D.val pos ok) g := by
  rintro ⟨a,b,h,ha,hb,hg⟩
  exact hg ((exact_value Y x D.val pos ok g).mpr
    (((D.andGate h).2.2 x).mpr ⟨(exact_value Y x D.val pos ok a).mp ha,
    (exact_value Y x D.val pos ok b).mp hb⟩))

/-- Both signs of each feature and a complementary AND are actually present.
Only these gates are needed to force joint compatibility. -/
def Paid (D : DAG K Z) :=
  ∀ i, ∃ a b c, D.node c = .meet a b ∧
    (∀ z, D.val a z ↔ P i z) ∧ (∀ z, D.val b z ↔ ¬ P i z)

variable (D : DAG K Z) (F : Witness Z)

theorem forces_signs (paid : Paid P D) (lit : Licensed D F)
    (none : ∀ g, ¬ Loss D F g) (i : I) :
    F.accepts (fun y => P i y ↔ P i F.x) ∧
    ¬ F.accepts (Opposite F.x P i) := by
  obtain ⟨a,b,c,h,ha,hb⟩ := paid i
  have yes := propagate D F lit (fun g _ => none g)
  have incompatible (p : F.accepts (D.val a)) (q : F.accepts (D.val b)) : False := by
    apply none c
    refine ⟨a,b,h,p,q,fun e => F.empty ?_⟩
    apply F.up _ e
    intro z _ hz
    obtain ⟨u,v⟩ := ((D.andGate h).2.2 z).mp hz
    exact (hb z).mp v ((ha z).mp u)
  by_cases t : P i F.x
  · have u := yes a ((ha F.x).mpr t)
    refine ⟨F.up (fun y _ v => iff_of_true ((ha y).mp v) t) u, fun w =>
      incompatible u (F.up ?_ w)⟩
    exact fun y _ v => (hb y).mpr fun py => v (iff_of_true py t)
  · have u := yes b ((hb F.x).mpr t)
    refine ⟨F.up (fun y _ v => iff_of_false ((hb y).mp v) t) u, fun w =>
      incompatible (F.up ?_ w) u⟩
    intro y _ v
    apply (ha y).mpr
    exact Classical.byContradiction fun n => v (iff_of_false n t)

theorem forces_joint (paid : Paid P D) (lit : Licensed D F)
    (none : ∀ g, ¬ Loss D F g) : Joint F.neg F.x P := by
  intro i j
  have signs := forces_signs P D F paid lit none
  by_contra nm
  apply (signs j).2
  exact F.up (fun y e a b => nm ⟨y,e,a,b⟩) (signs i).1

/-- The table of missing pairs is the largest two-literal disjunction
vanishing on every negative. -/
def forbidden (i j : I) (p q : Prop) :=
  ¬ ∃ y, Y y ∧ (P i y ↔ p) ∧ (P j y ↔ q)

def readout (z : Z) := ∃ i j, forbidden Y P i j (P i z) (P j z)

theorem negative_zero {y : Z} (h : Y y) : ¬ readout Y P y := by
  rintro ⟨i,j,a⟩
  exact a ⟨y,h,Iff.rfl,Iff.rfl⟩

theorem complete : readout Y P x ↔ ¬ Joint Y x P := by
  constructor
  · rintro ⟨i,j,bad⟩ matchAll
    exact bad (matchAll i j)
  · intro h
    by_contra empty
    exact h (fun i j => Classical.byContradiction fun no => empty ⟨i,j,no⟩)

#print axioms generated
#print axioms exact_match
#print axioms exact_value
#print axioms survives
#print axioms forces_signs
#print axioms forces_joint
#print axioms negative_zero
#print axioms complete

end CompactFusion.Pairs
