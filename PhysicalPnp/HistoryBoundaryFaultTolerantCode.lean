import PhysicalPnp.HistoryBoundaryOrderedClasses
import Mathlib.Data.Finset.Prod

/-! Repeating each positive port in a disjoint block gives a threshold
readout for bounded losses and insertions. The budget can hold separately
in every block. The proof allows the errors in different blocks to agree. -/
namespace PhysicalPnp.HistoryBoundaryFaultTolerant

abbrev Port (A : Type) (losses insertions : ℕ) := A × Fin (losses+insertions+1)
abbrev Cell (A : Type) (losses insertions : ℕ) := Finset (Port A losses insertions)

/-- At most s previously present ports disappear and at most e new ones appear. -/
def Faults [DecidableEq A] (s e : ℕ) (before after : Finset A) : Prop :=
  (before \ after).card≤s ∧ (after \ before).card≤e

theorem faults_refl [DecidableEq A] (s e : ℕ) (a : Finset A) : Faults s e a a := by
  simp [Faults]

def spread (s e : ℕ) (active : Finset A) : Cell A s e := active ×ˢ Finset.univ

def block (s e : ℕ) (a : A) : Cell A s e := spread s e {a}

def slice [DecidableEq A] (s e : ℕ) (a : A) (input : Cell A s e) :=
  block s e a ∩ input

def decode [Fintype A] [DecidableEq A] (s e : ℕ) (input : Cell A s e) : Finset A :=
  Finset.univ.filter (fun a=>e<(slice s e a input).card)

theorem block_size (s e : ℕ) (a : A) : (block s e a).card=s+e+1 := by
  simp [block,spread]

theorem port_count (A : Type) [Fintype A] (s e : ℕ) :
    Fintype.card (Port A s e)=Fintype.card A*(s+e+1) := by simp [Port]

theorem spread_mono (s e : ℕ) {a b : Finset A} (sub : a⊆b) :
    spread s e a⊆spread s e b := Finset.product_subset_product_left sub

theorem decode_mono [Fintype A] [DecidableEq A] (s e : ℕ) {a b : Cell A s e} (sub : a⊆b) :
    decode s e a⊆decode s e b := by
  intro j h
  have small:=(Finset.mem_filter.mp h).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,small.trans_le
    (Finset.card_le_card (Finset.inter_subset_inter_left sub))⟩

def BlockFaults [DecidableEq A] (s e : ℕ) (before after : Cell A s e) : Prop :=
  ∀a, Faults s e (slice s e a before) (slice s e a after)

private theorem local_difference [DecidableEq A] (u a b : Finset A) :
    (u∩a) \ (u∩b) ⊆ a \ b := by
  intro j hj
  obtain ⟨ja,away⟩:=Finset.mem_sdiff.mp hj
  obtain ⟨ju,ja⟩:=Finset.mem_inter.mp ja
  exact Finset.mem_sdiff.mpr ⟨ja,fun jb=>away (Finset.mem_inter.mpr ⟨ju,jb⟩)⟩

theorem faults_per_block [DecidableEq A] (s e : ℕ) {a b : Cell A s e} (h : Faults s e a b) :
    BlockFaults s e a b := fun j=>
  ⟨(Finset.card_le_card (local_difference (block s e j) a b)).trans h.1,
    (Finset.card_le_card (local_difference (block s e j) b a)).trans h.2⟩

theorem slice_spread [DecidableEq A] (s e : ℕ) (a : A) (active : Finset A) :
    slice s e a (spread s e active)=if a∈active then block s e a else ∅ := by
  ext ⟨j,i⟩
  by_cases eq : j=a
  · subst j; by_cases h:a∈active <;> simp [slice,block,spread,h]
  · by_cases h:a∈active <;> simp [slice,block,spread,eq,Ne.symm eq,h]

/-- Each present coordinate retains at least e+1 witnesses; each absent
coordinate acquires at most e. Thresholding recovers the original subset. -/
theorem decode_blocks [Fintype A] [DecidableEq A] (s e : ℕ) (active : Finset A)
    (observed : Cell A s e) (good : BlockFaults s e (spread s e active) observed) :
    decode s e observed=active := by
  ext j
  simp only [decode,Finset.mem_filter,Finset.mem_univ,true_and]
  have atPort:=good j
  rw [slice_spread] at atPort
  by_cases present : j∈active
  · rw [if_pos present] at atPort
    have hit:=atPort.1
    have count:=Finset.card_sdiff_add_card_inter (block s e j) (slice s e j observed)
    have sub : slice s e j observed⊆block s e j := Finset.inter_subset_left
    rw [Finset.inter_eq_right.mpr sub,block_size] at count
    exact iff_of_true (by omega) present
  · rw [if_neg present] at atPort
    have extra:=atPort.2
    simp only [Finset.sdiff_empty] at extra
    exact iff_of_false (by omega) present

theorem decode_faults [Fintype A] [DecidableEq A] (s e : ℕ) (active : Finset A)
    (observed : Cell A s e) (good : Faults s e (spread s e active) observed) :
    decode s e observed=active := decode_blocks s e active observed (faults_per_block s e good)

@[simp] theorem decode_spread [Fintype A] [DecidableEq A] (s e : ℕ) (active : Finset A) :
    decode s e (spread s e active)=active := decode_faults s e active _ (faults_refl ..)

/-- A perturbation can be applied to every site immediately after loading
and again after every tick. This relation permits coordination across sites,
across times, and with earlier observations. -/
structure Trace (allowed : C→C→Prop) (rule : Rule C) (load : ℤ→C) (states : ℕ→ℤ→C) : Prop where
  initial : ∀i,allowed (load i) (states 0 i)
  refresh : ∀t i,allowed (tickLine rule (states t) i) (states (t+1) i)

theorem clean_trace (allowed : C→C→Prop) (refl : ∀a,allowed a a) (rule : Rule C) (load : ℤ→C) :
    Trace allowed rule load (evolve rule load) := ⟨fun _=>refl _,fun _ _=>refl _⟩

theorem Trace.weaken {f g : C→C→Prop} {rule : Rule C} {load : ℤ→C} {states : ℕ→ℤ→C}
    (h : Trace f rule load states) (le_ : ∀a b,f a b→g a b) : Trace g rule load states :=
  ⟨fun i=>le_ _ _ (h.initial i),fun t i=>le_ _ _ (h.refresh t i)⟩

end PhysicalPnp.HistoryBoundaryFaultTolerant
