import PhysicalPnp.TourSwitchPairedRaw
import PhysicalPnp.TourSwitchDisjointRank

/-! Exact binary-field dimension at every split of the switch *choices*
for a single, fully disclosed graph. A pair is shared when one of its
bits has been read and the other is still to come. -/
namespace PhysicalPnp.TourSwitchPaired

open TourSwitchLaneIndex (Block Bits)
open TourSwitchLaneDialogue (Mask apart)

structure Layout (m : ℕ) where
  first : Bits m
  second : Bits m

abbrev Layout.Shared (J : Layout m) := {i : Block m // J.first i≠J.second i}

def Layout.join (J : Layout m) (a b : Pattern m) : Pattern m :=
  (fun i => if J.first i then a.1 i else b.1 i,fun i => if J.second i then a.2 i else b.2 i)

def Layout.ok (J : Layout m) (a b : Pattern m) :=
  apart (J.join a b).1 (J.join a b).2

instance (J : Layout m) (a b : Pattern m) : Decidable (J.ok a b) :=
  TourSwitchDisjointRank.decidableApart _ _

theorem verdict (J : Layout m) (a b : Pattern m) :
    (successor (number m).symm (J.join a b)).IsCycleOn Set.univ ↔ J.ok a b :=
  successor_cycle _ _

def Layout.extend (J : Layout m) (bits : J.Shared → Bool) : Bits m := fun i =>
  if h : J.first i≠J.second i then bits ⟨i,h⟩ else false

def Layout.duplicate (J : Layout m) (bits : J.Shared → Bool) : Pattern m :=
  (J.extend bits,J.extend bits)

private theorem swap_bit (a b : Bool) : (a=true → b=false) ↔ (b=true → a=false) := by
  cases a <;> cases b <;> decide

theorem embedded (J : Layout m) (x y : J.Shared → Bool) :
    J.ok (J.duplicate x) (J.duplicate y) ↔ ∀ i, x i=true → y i=false := by
  let u := J.join (J.duplicate x) (J.duplicate y)
  have shared (i : J.Shared) : (u.1 i.1=true → u.2 i.1=false) ↔ (x i=true → y i=false) := by
    simp only [u,Layout.join,Layout.duplicate,Layout.extend,dif_pos i.property]
    have ne := i.property
    cases h : J.first i.1 <;> cases k : J.second i.1 <;> simp_all [swap_bit]
  constructor
  · intro yes i
    exact (shared i).1 (yes i.val)
  · intro clear i
    by_cases mixed : J.first i≠J.second i
    · exact (shared ⟨i,mixed⟩).2 (clear _)
    · simp [Layout.join,Layout.duplicate,Layout.extend,mixed]

/-- A classical sender can store the actual left bit in each split pair. -/
def Layout.signature (J : Layout m) (a : Pattern m) (i : J.Shared) :=
  if J.first i.1 then a.1 i.1 else a.2 i.1

def Layout.westOK (J : Layout m) (a : Pattern m) : Prop :=
  ∀ i, J.first i=true → J.second i=true → a.1 i=true → a.2 i=false

instance (J : Layout m) (a : Pattern m) : Decidable (J.westOK a) :=
  inferInstanceAs (Decidable (∀ i, J.first i=true → J.second i=true → a.1 i=true → a.2 i=false))

theorem separated (J : Layout m) (a b : Pattern m) :
    J.ok a b ↔ J.westOK a ∧ J.ok (J.duplicate (J.signature a)) b := by
  have one (i : Block m) : ((J.join a b).1 i=true → (J.join a b).2 i=false) ↔
      (J.first i=true → J.second i=true → a.1 i=true → a.2 i=false) ∧
      ((J.join (J.duplicate (J.signature a)) b).1 i=true →
        (J.join (J.duplicate (J.signature a)) b).2 i=false) := by
    cases h : J.first i <;> cases k : J.second i <;>
      simp [Layout.join,Layout.duplicate,Layout.extend,Layout.signature,h,k]
  exact ⟨fun h => ⟨fun i => ((one i).1 (h i)).1,fun i => ((one i).1 (h i)).2⟩,
    fun ⟨left,right⟩ i => (one i).2 ⟨left i,right i⟩⟩

open Classical in
theorem lower (J : Layout m) {S : Type*} [Fintype S] (a : Pattern m → S → ZMod 2)
    (d : S → Pattern m → ZMod 2)
    (factor : ∀ x y, (if J.ok x y then (1:ZMod 2) else 0)=∑ s,a x s*d s y) :
    2^(Fintype.card J.Shared)≤Fintype.card S := by
  let e := Fintype.equivFin J.Shared
  let embed (x : Mask (Fintype.card J.Shared)) := J.duplicate (fun i => x (e i))
  have spec (x y : Mask (Fintype.card J.Shared)) : J.ok (embed x) (embed y) ↔ apart x y := by
    dsimp only [embed]
    rw [embedded]
    exact ⟨fun h i => by simpa using h (e.symm i),fun h i => h (e i)⟩
  apply TourSwitchDisjointRank.factor_width (fun x => a (embed x)) (fun s y => d s (embed y))
  intro x y
  simpa only [spec] using factor (embed x) (embed y)

/-- A column for each possible left signature realizes the rank bound.
Once a completed pair fails, the sender contributes the all-zero row. -/
theorem upper (J : Layout m) :
    ∃ (a : Pattern m → (J.Shared → Bool) → ZMod 2) (d : (J.Shared → Bool) → Pattern m → ZMod 2),
      ∀ x y, (if J.ok x y then (1:ZMod 2) else 0)=∑ s,a x s*d s y := by
  classical
  refine ⟨fun x s => if J.westOK x ∧ s=J.signature x then 1 else 0,
    fun s y => if J.ok (J.duplicate s) y then 1 else 0,?_⟩
  intro x y
  rw [Finset.sum_eq_single (J.signature x)]
  · by_cases good : J.westOK x <;> simp [good,separated J x y]
  · intro s _ ne
    simp [ne]
  · simp

def blockedOrder (m : ℕ) : Layout m := ⟨fun _ => true,fun _ => false⟩

theorem blocked_card (m : ℕ) : Fintype.card (blockedOrder m).Shared=m+1 := by
  simp [Layout.Shared,blockedOrder,Block]

theorem blocked_lower {S : Type*} [Fintype S] (a : Pattern m → S → ZMod 2) (d : S → Pattern m → ZMod 2)
    (factor : ∀ x y, (if (blockedOrder m).ok x y then (1:ZMod 2) else 0)=∑ s,a x s*d s y) :
    2^(m+1)≤Fintype.card S := by simpa only [blocked_card] using lower (blockedOrder m) a d factor

/-- Among the first t switches in the interleaved order x₀,y₀,x₁,y₁,...
at most one pair has only one of its two flags present. -/
def pairedOrder (m t : ℕ) : Layout m :=
  ⟨fun i => decide (2*i.val<t),fun i => decide (2*i.val+1<t)⟩

theorem paired_card (m t : ℕ) : Fintype.card (pairedOrder m t).Shared≤1 := by
  apply Fintype.card_le_one_iff.mpr
  intro i j
  have atCut (a : (pairedOrder m t).Shared) : 2*a.val.val+1=t := by
    have ne := a.property
    change decide (2*a.val.val<t)≠decide (2*a.val.val+1<t) at ne
    by_contra h
    apply ne
    exact decide_eq_decide.mpr (by omega)
  exact Subtype.ext (Fin.ext (by have := atCut i; have := atCut j; omega))

theorem paired_width (m t : ℕ) : Fintype.card ((pairedOrder m t).Shared → Bool)≤2 := by
  rw [Fintype.card_fun,Fintype.card_bool]
  simpa using Nat.pow_le_pow_right (by decide : 0<2) (paired_card m t)

end PhysicalPnp.TourSwitchPaired
