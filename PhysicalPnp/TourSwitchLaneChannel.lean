import PhysicalPnp.TourSwitchSATSuccessor
import PhysicalPnp.TourSwitchMergeWalk
import PhysicalPnp.TourSwitchLayers
import Mathlib.Data.Fintype.Perm

/-! One deterministic message crosses the cut between two fixed layers. Its
sender sees the entire first permutation and its receiver knows the entire
second permutation. They must decide the tour on every input without error.
Only the message value can carry information across this cut. -/
namespace PhysicalPnp.TourSwitchLaneChannel

open Equiv Equiv.Perm
abbrev LanePerm (k : ℕ) := Perm (Fin k)
def Tour (p r : LanePerm k) : Prop := (r*p).IsCycleOn Set.univ

/-- Make a full lane cycle with the specified directed edge by conjugating
rotation with a transposition that fixes its source. -/
theorem cycle_through (hk : 2≤k) (j i : Fin k) (ne : j≠i) :
    ∃c : LanePerm k,c.IsCycleOn Set.univ ∧ c j=i := by
  let s := finRotate k
  let t := Equiv.swap (s j) i
  have moved : s j≠j := Equiv.Perm.mem_support.mp (by
    rw [show s.support=(Finset.univ : Finset (Fin k)) from support_finRotate_of_le hk]; simp)
  have fix : t j=j := Equiv.swap_apply_of_ne_of_ne moved.symm ne
  have inverse : t⁻¹ j=j := t.symm_apply_eq.mpr fix.symm
  refine ⟨t*s*t⁻¹,?_,?_⟩
  · simpa [s,t.surjective.range_eq] using
      (TourSwitchSAT.rotation_cycle k).conj (g:=t)
  · rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,inverse]
    exact Equiv.swap_apply_left ..

theorem separate (hk : 2≤k) {p q : LanePerm k} (hne : p≠q) :
    ∃r : LanePerm k,Tour p r ∧ ¬Tour q r := by
  obtain ⟨i,hi⟩ : ∃i,p i≠q i := by
    by_contra! h
    exact hne (Equiv.ext h)
  let j := p.symm (q i)
  have ne : j≠i := fun eq=>hi ((p.symm_apply_eq.mp eq).symm)
  obtain ⟨c,full,edge⟩ := cycle_through hk j i ne
  refine ⟨c*p⁻¹,by simpa [Tour,mul_assoc] using full,?_⟩
  intro bad
  have fixed : ((c*p⁻¹)*q) i=i := edge
  have same := bad.2 (Set.mem_univ i) (Set.mem_univ j)
  exact ne (same.eq_of_left fixed).symm

def Exact (send : LanePerm k→Γ) (read : Γ→LanePerm k→Bool) : Prop :=
  ∀p r,read (send p) r=true ↔ Tour p r

theorem sender_injective (hk : 2≤k) {send : LanePerm k→Γ} {read : Γ→LanePerm k→Bool}
    (exact_ : Exact send read) : Function.Injective send := by
  intro p q eq
  by_contra different
  obtain ⟨r,yes,no_⟩ := separate hk different
  exact no_ ((exact_ q r).mp (eq ▸ (exact_ p r).mpr yes))

theorem alphabet_lower [Fintype Γ] (hk : 2≤k) {send : LanePerm k→Γ} {read : Γ→LanePerm k→Bool}
    (exact_ : Exact send read) : k.factorial≤Fintype.card Γ := by
  simpa only [Fintype.card_perm,Fintype.card_fin] using Fintype.card_le_of_injective send
    (sender_injective hk exact_)

/-- A public indexed reader writes each composed successor once, then uses
the existing bounded orbit test. The cost allows one lookup in each input
table plus a write per lane. These are random-access units. -/
def direct (p r : LanePerm k) : TourSwitchMerge.Meter Bool :=
  let tab := Vector.ofFn (fun i=>r (p i))
  let check := TourSwitchMerge.check tab
  ⟨check.value,check.work+3*k+1⟩

theorem direct_exact (k : ℕ) : Exact (Γ:=LanePerm k) id (fun p r=>(direct p r).value) :=
  fun p r=>TourSwitchMerge.check_spec _ (r*p) (fun _=>by simp [Vector.get,Equiv.Perm.mul_apply])

theorem direct_work (p r : LanePerm k) : (direct p r).work≤2*k^2+7*k+4 := by
  have h := TourSwitchMerge.check_work (Vector.ofFn (fun i=>r (p i)))
  unfold direct
  dsimp only
  nlinarith

theorem alphabet_iff (Γ : Type*) [Fintype Γ] (hk : 2≤k) :
    (∃ (send : LanePerm k→Γ) (read : Γ→LanePerm k→Bool),Exact send read) ↔
      k.factorial≤Fintype.card Γ := by
  constructor
  · rintro ⟨s,r,h⟩; exact alphabet_lower hk h
  · intro room
    classical
    have size : Fintype.card (LanePerm k)≤Fintype.card Γ := by simpa only [Fintype.card_perm,Fintype.card_fin] using room
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
    refine ⟨e,fun g r=>decide (∃p : LanePerm k,e p=g ∧ Tour p r),?_⟩
    intro p r
    simp [e.injective.eq_iff]

theorem bits_iff (hk : 2≤k) (h : ℕ) :
    (∃ (send : LanePerm k→Fin h→Bool) (read : (Fin h→Bool)→LanePerm k→Bool),Exact send read) ↔
      k.factorial≤2^h := by
  simpa using alphabet_iff (Fin h→Bool) hk

/-- A packet occupying h sites, each of alphabet size a, has at most a^h
distinguishable values in this explicit, noiseless channel. -/
theorem capacity [Fintype Γ] (hk : 2≤k) {send : LanePerm k→Fin h→Γ}
    {read : (Fin h→Γ)→LanePerm k→Bool} (exact_ : Exact send read) : k.factorial≤(Fintype.card Γ)^h := by
  simpa using alphabet_lower hk exact_

def layers (p r : LanePerm k) : Fin 2→LanePerm k := ![p,r]

theorem graph_iff (p r : LanePerm k) : (TourSwitchLayers.lift (layers p r)).IsCycleOn Set.univ ↔ Tour p r := by
  rw [TourSwitchLayers.tour_iff,TourSwitchLayers.lap_list]
  simp [layers,List.ofFn_succ,TourSwitchLayers.runList,Tour]

end PhysicalPnp.TourSwitchLaneChannel
