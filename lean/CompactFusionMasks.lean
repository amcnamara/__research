import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Ring

namespace CompactFusion

/-- The predicate only sees the trace on the negative set. -/
structure Witness (Z : Type*) where
  x : Z
  neg : Z → Prop
  excludes : ¬ neg x
  accepts : (Z → Prop) → Prop
  empty : ¬ accepts (fun _ => False)
  up : ∀ {p q}, (∀ z, neg z → p z → q z) → accepts p → accepts q

/-- Gates are names. Both children may be used any number of times. -/
inductive Node (I : Type*)
  | source
  | meet (a b : I)
  | join (a b : I)

structure DAG (I Z : Type*) where
  node : I → Node I
  depth : I → ℕ
  val : I → Z → Prop
  andGate : ∀ {g a b}, node g = .meet a b →
    depth a < depth g ∧ depth b < depth g ∧ ∀ z, val g z ↔ val a z ∧ val b z
  orGate : ∀ {g a b}, node g = .join a b →
    depth a < depth g ∧ depth b < depth g ∧ ∀ z, val g z ↔ val a z ∨ val b z

variable {I Z : Type*} (D : DAG I Z) (F : Witness Z)

def Licensed := ∀ g, D.node g = .source → D.val g F.x → F.accepts (D.val g)

def Loss (g : I) : Prop :=
  ∃ a b, D.node g = .meet a b ∧ F.accepts (D.val a) ∧
    F.accepts (D.val b) ∧ ¬ F.accepts (D.val g)

/-- Only true-gate losses are needed for propagation. -/
theorem propagate (lit : Licensed D F)
    (survive : ∀ g, D.val g F.x → ¬ Loss D F g) :
    ∀ g, D.val g F.x → F.accepts (D.val g) := by
  suffices aux : ∀ n g, D.depth g < n → D.val g F.x → F.accepts (D.val g) from
    fun g => aux (D.depth g + 1) g (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro g h; omega
  | succ n ih =>
    intro g bound hit
    cases op : D.node g with
    | source => exact lit g op hit
    | meet a b =>
      obtain ⟨pa, pb, gate⟩ := D.andGate op
      obtain ⟨ha, hb⟩ := (gate _).mp hit
      by_contra fail
      exact survive g hit ⟨a, b, op, ih a (by omega) ha, ih b (by omega) hb, fail⟩
    | join a b =>
      obtain ⟨pa, pb, gate⟩ := D.orGate op
      rcases (gate _).mp hit with ha | hb
      · exact F.up (fun z _ h => (gate z).mpr (.inl h)) (ih a (by omega) ha)
      · exact F.up (fun z _ h => (gate z).mpr (.inr h)) (ih b (by omega) hb)

/-- An existential ordinary violation and a true violation are different events. -/
theorem correct_needs_active (lit : Licensed D F)
    (g : I) (positive : D.val g F.x) (negative : ∀ z, F.neg z → ¬ D.val g z) :
    ∃ i, D.val i F.x ∧ Loss D F i := by
  by_contra h
  have reach := propagate D F lit (fun i hit err => h ⟨i, hit, err⟩) g positive
  exact F.empty (F.up (fun z hz hyp => negative z hz hyp) reach)

/-- Exact and rounded circular windows in units of one high-byte bucket. -/
abbrev Core (t j : ℤ) := (j - t) % 256 = 0
def Wide (t j : ℤ) := (j - t + 1) % 256 ≤ 2
def Test (t j : ℤ) := (j - t + 1) % 256 ≤ 1

theorem one_carry {h : ℤ} (hp : 0 < h) (u v : ℤ) :
    u / h + v / h ≤ (u + v) / h ∧ (u + v) / h ≤ u / h + v / h + 1 := by
  have a := Int.ediv_add_emod u h
  have b := Int.ediv_add_emod v h
  have c := Int.emod_lt_of_pos u hp
  have d := Int.emod_lt_of_pos v hp
  have e := Int.emod_nonneg u hp.ne'
  have f := Int.emod_nonneg v hp.ne'
  constructor
  · apply (Int.le_ediv_iff_mul_le hp).mpr
    rw [Int.mul_comm, Int.mul_add]
    omega
  · suffices (u + v) / h < u / h + v / h + 1 + 1 by omega
    apply (Int.ediv_lt_iff_lt_mul hp).mpr
    rw [Int.mul_comm, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one]
    omega

theorem rounding {h : ℤ} (hp : 0 < h) (u v t : ℤ) :
    (Core t ((u + v) / h) → Test t (u / h + v / h)) ∧
    (Test t (u / h + v / h) → Wide t ((u + v) / h)) := by
  have range := one_carry hp u v
  unfold Core Test Wide
  constructor <;> intro ha <;> omega

/-- The state property uses only the exact mask, independent of which
history produced its possibly rounded test. -/
def Survives (bins : Z → ℤ) : Prop := ∀ t, t = 0 ∨ t = 64 → Core t (bins F.x) →
    F.accepts (fun z => Wide t (bins z)) ∧
    ¬ F.accepts (fun z => ¬ Wide t (bins z))

def Paid (bins : Z → ℤ) : Prop := ∀ t, t = 0 ∨ t = 64 →
    ∃ p q g, D.node g = .meet p q ∧
      (∀ z, D.val q z ↔ ¬ D.val p z) ∧
      (∀ z, Core t (bins z) → D.val p z) ∧
      (∀ z, D.val p z → Wide t (bins z))

theorem no_loss (lit : Licensed D F) (survive : ∀ g, ¬ Loss D F g)
    {bins : Z → ℤ} (paid : Paid D bins) : Survives F bins := by
  intro t ht ht'
  obtain ⟨p,q,g,node,flip,lo,hi⟩ := paid t ht
  have pos := propagate D F lit (fun i _ => survive i) p (lo F.x ht')
  refine ⟨F.up (fun z _ => hi z) pos, ?_⟩
  intro acc
  have neg : F.accepts (D.val q) :=
    F.up (fun z _ hn => (flip z).mpr (fun h => hn (hi z h))) acc
  refine survive g ⟨p,q,node,pos,neg,?_⟩
  intro both
  apply F.empty
  refine F.up (fun z _ hg => ?_) both
  obtain ⟨yes,no⟩ := ((D.andGate node).2.2 z).mp hg
  exact (flip z).mp no yes

/-- A codeword translates its own score by the length 64h. At a
different message, distance at least 8h puts the change in [-64h,48h].
Residues are taken modulo 256h. -/
theorem translated_bin {h v u j : ℤ} (hp : 0 < h)
    (hi : v ≤ u + (48 + 256 * j) * h)
    (lo : u + (-64 + 256 * j) * h ≤ v) :
    ¬ (Wide 0 (u / h) ∧ Wide 64 (v / h)) := by
  have a := Int.ediv_le_ediv hp hi
  have b := Int.ediv_le_ediv hp lo
  rw [Int.add_mul_ediv_right _ _ hp.ne'] at a b
  unfold Wide
  omega

theorem own_bin {h v u j : ℤ} (hp : 0 < h)
    (change : v = u + (64 + 256 * j) * h) (core : Core 0 (u / h)) :
    Core 64 (v / h) := by
  rw [change, Int.add_mul_ediv_right _ _ hp.ne']
  unfold Core at *
  omega

variable {Ω : Type*} (score : Ω → Z → ℤ) (adj : Ω ≃ Ω)

def Buckets (h : ℤ) (a : Ω) (z : Z) := score a z / h

def CodeStep (h : ℤ) : Prop :=
    (∀ a, ∃ j, score (adj a) F.x = score a F.x + (64 + 256 * j) * h) ∧
    ∀ a y, F.neg y → ∃ j,
      score a y + (-64 + 256 * j) * h ≤ score (adj a) y ∧
      score (adj a) y ≤ score a y + (48 + 256 * j) * h

theorem separate {h : ℤ} (hp : 0 < h) (step : CodeStep F score adj h)
    (a : Ω) (core : Core 0 (Buckets score h a F.x)) :
    ¬ (Survives F (Buckets score h a) ∧ Survives F (Buckets score h (adj a))) := by
  rintro ⟨one,two⟩
  obtain ⟨j,e⟩ := step.1 a
  have yes := (one 0 (Or.inl rfl) core).1
  have no := (two 64 (Or.inr rfl) (own_bin hp e core)).2
  apply no
  refine F.up (fun z nz hz hz' => ?_) yes
  obtain ⟨_,lo,hi⟩ := step.2 a z nz
  exact translated_bin hp hi lo ⟨hz,hz'⟩

open Finset

theorem density [Fintype Ω] {h : ℤ} (hp : 0 < h) (step : CodeStep F score adj h)
    (targets bad : Finset Ω)
    (at_zero : ∀ a ∈ targets, Core 0 (Buckets score h a F.x))
    (plenty : Fintype.card Ω ≤ 256 * targets.card)
    (avoids : ∀ a, a ∉ bad → Survives F (Buckets score h a)) :
    Fintype.card Ω ≤ 512 * bad.card := by
  classical
  have cover : targets ⊆ bad ∪ bad.image adj.symm := by
    intro a belongs
    rw [mem_union]
    by_cases lost : a ∈ bad
    · exact Or.inl lost
    right
    have other : adj a ∈ bad := by
      by_contra n
      exact separate F score adj hp step a (at_zero _ belongs) ⟨avoids _ lost,avoids _ n⟩
    exact mem_image.mpr ⟨adj a,other,adj.symm_apply_apply a⟩
  have size := (card_le_card cover).trans (card_union_le _ _)
  rw [card_image_of_injective _ adj.symm.injective] at size
  omega


section Code
variable {J : Type*} [Fintype J] (c : Z → J → Bool)
variable {q h : ℕ}

def sign (b : Bool) : ℤ := if b then 1 else -1

def dot (a : J → ZMod q) (z : Z) := ∑ i, ((a i).val : ℤ) * sign (c z i)

def shift (q : ℕ) (u : J → ℤ) : Equiv.Perm (J → ZMod q) :=
  Equiv.addRight (fun i => (u i : ZMod q))

theorem dot_shift [NeZero q] (a : J → ZMod q) (u : J → ℤ) (z : Z) :
    ∃ j : ℤ, dot c (shift q u a) z =
      dot c a z + ∑ i, u i * sign (c z i) + (q : ℤ) * j := by
  have divi : (q : ℤ) ∣ dot c (shift q u a) z -
      (dot c a z + ∑ i, u i * sign (c z i)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    rw [Int.cast_sub, sub_eq_zero, Int.cast_add]
    simp only [dot, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    change (a i + (u i : ZMod q)) * _ = _
    rw [add_mul]
  obtain ⟨j,e⟩ := divi
  exact ⟨j, by omega⟩

def dist (x y : Z) := (univ.filter fun i => c x i ≠ c y i).card

theorem sign_dot (x y : Z) : (∑ i, sign (c x i) * sign (c y i)) =
    (Fintype.card J : ℤ) - 2 * (dist c x y : ℤ) := by
  have prod (a b : Bool) : sign a * sign b =
      1 - 2 * (if a ≠ b then 1 else 0 : ℤ) := by
    cases a <;> cases b <;> decide
  simp only [prod]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp [dist]

variable [NeZero (256*h)]

theorem code_step (len : Fintype.card J = 64*h)
    (apart : ∀ y, F.neg y → 8*h ≤ dist c F.x y) :
    CodeStep F (dot (q := 256*h) c)
      (shift (256*h) (fun j => sign (c F.x j))) h := by
  have eq (a : J → ZMod (256*h)) (y : Z) : ∃ j : ℤ,
      dot c (shift (256*h) (fun i => sign (c F.x i)) a) y =
      dot c a y + ((64 : ℤ) * h - 2 * dist c F.x y) + (256*j) * h := by
    obtain ⟨j,w⟩ := dot_shift c a (fun i => sign (c F.x i)) y
    rw [sign_dot, len] at w
    refine ⟨j, ?_⟩
    rw [w, Int.natCast_mul, Int.natCast_mul]; ring
  constructor
  · intro a
    obtain ⟨j,w⟩ := eq a F.x
    refine ⟨j, ?_⟩
    have dd : dist c F.x F.x = 0 := by simp [dist]
    rw [w,dd]
    simp only [Int.natCast_zero]; ring
  · intro a y ny
    obtain ⟨j,w⟩ := eq a y
    refine ⟨j, ?_⟩
    have bound : dist c F.x y ≤ Fintype.card J := card_le_univ _
    have low := apart y ny
    rw [w,add_mul,add_mul]
    omega

theorem code_density [DecidableEq J] (hp : 0 < h) (len : Fintype.card J = 64*h)
    (apart : ∀ y, F.neg y → 8*h ≤ dist c F.x y)
    (bad : Finset (J → ZMod (256*h)))
    (avoids : ∀ a, a ∉ bad → Survives F (Buckets (dot c) h a)) :
    Fintype.card (J → ZMod (256*h)) ≤ 512 * bad.card := by
  classical
  have pos : (0 : ℤ) < h := by omega
  let S := univ.filter (fun a : J → ZMod (256*h) => Core 0 (Buckets (dot c) h a F.x))
  refine density F _ _ pos (code_step F c len apart) S bad
    (fun a ha => (mem_filter.mp ha).2) ?_ avoids
  have nz : 0 < Fintype.card J := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp nz
  let turn (r : Fin 256) (j : J) : ℤ :=
    if j = i then r.val * (h : ℤ) * sign (c F.x i) else 0
  let t (r : Fin 256) := shift (256*h) (turn r)
  have hit (a : J → ZMod (256*h)) : ∃ r, t r a ∈ S := by
    let r : Fin 256 := ⟨((- (dot c a F.x / h)) % 256).toNat, by omega⟩
    refine ⟨r, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    obtain ⟨j,e⟩ := dot_shift c a (turn r) F.x
    have rel : (∑ l, turn r l * sign (c F.x l)) = (r.val : ℤ) * h := by
      simp only [turn, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
      cases hh : c F.x i <;> simp [sign]
    have val : dot c (t r a) F.x = dot c a F.x + (r.val + 256 * j) * h := by
      rw [rel,Int.natCast_mul] at e
      unfold t
      rw [e]; ring
    unfold Core Buckets
    rw [val, Int.add_mul_ediv_right _ _ pos.ne']
    dsimp [r]
    omega
  have cover : univ ⊆ univ.biUnion (fun r => S.image (t r).symm) := by
    intro a _
    obtain ⟨r,hr⟩ := hit a
    exact mem_biUnion.mpr ⟨r, mem_univ r,mem_image.mpr ⟨t r a,hr,(t r).symm_apply_apply _⟩⟩
  have card := (card_le_card cover).trans card_biUnion_le
  rw [sum_const_nat (m := S.card) (fun r _ => card_image_of_injective _ (t r).symm.injective)] at card
  simpa using card


/-- A shared DAG can pay for an arbitrary list of masks, using any
implementation of the two windows between the small and large tests.
A surviving witness confines that whole list to one small set fixed
before the circuit. -/
theorem confines (I : Type*) [DecidableEq J] (hp : 0 < h) (len : Fintype.card J = 64*h)
    (apart : ∀ y, F.neg y → 8*h ≤ dist c F.x y) :
    ∃ bad : Finset (J → ZMod (256*h)),
      Fintype.card (J → ZMod (256*h)) ≤ 512 * bad.card ∧
      ∀ (E : DAG I Z), Licensed E F → (∀ g, ¬ Loss E F g) →
        ∀ a : J → ZMod (256*h), Paid E (Buckets (dot c) h a) → a ∉ bad := by
  classical
  let bad := univ.filter (fun a : J → ZMod (256*h) => ¬ Survives F (Buckets (dot c) h a))
  refine ⟨bad, code_density F c hp len apart bad ?_, ?_⟩
  · intro a ha
    by_contra fails
    exact ha (mem_filter.mpr ⟨mem_univ _,fails⟩)
  · intro E lit survives a paid ha
    exact (mem_filter.mp ha).2 (no_loss E F lit survives paid)

end Code

#print axioms CompactFusion.correct_needs_active
#print axioms CompactFusion.rounding
#print axioms CompactFusion.no_loss
#print axioms CompactFusion.confines

end CompactFusion
