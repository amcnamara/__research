import PhysicalPnp.WiringNinePhasePort
import Mathlib.Algebra.Order.Round

/-! One phase tick is one ninth of a revolution. Correcting each noisy
rotation to its nearest tick allows a fixed precision at every stage.
Without intermediate correction, adversarial offsets can add with one sign. -/
namespace PhysicalPnp.WiringNinePhase.Regeneration

open WiringCrossingDefect (lane)

noncomputable def nearest (y : ℝ) : ZMod 9 := (round y : ℤ)

theorem decode (i turns : ℤ) (offset : ℝ) (within : |offset|<1/2) :
    nearest ((i:ℝ)+offset-9*(turns:ℝ))=(i:ZMod 9) := by
  have quiet : round offset=0 := round_eq_zero_iff.mpr ⟨(abs_lt.mp within).1.le,(abs_lt.mp within).2⟩
  have regroup : (i:ℝ)+offset-9*(turns:ℝ)=offset+((i-9*turns:ℤ):ℝ) := by push_cast; ring
  rw [nearest,regroup,round_add_intCast,quiet,zero_add]
  push_cast
  simp [show (9:ZMod 9)=0 by decide]

structure Event where
  addend : ZMod 9
  offset : ℝ
  turns : ℤ

noncomputable def step (state : ZMod 9) (e : Event) : ZMod 9 :=
  nearest ((state.val:ℝ)+(e.addend.val:ℝ)+e.offset-9*(e.turns:ℝ))

theorem step_eq (state : ZMod 9) (e : Event) (small : |e.offset|<1/2) :
    step state e=state+e.addend := by
  have hit := decode ((state.val:ℤ)+e.addend.val) e.turns e.offset small
  simpa only [step,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val] using hit

theorem run (es : List Event) (state : ZMod 9) (small : ∀ e∈es, |e.offset|<1/2) :
    es.foldl step state=state+(es.map Event.addend).sum := by
  induction es generalizing state with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih _ (fun z mem => small z (by simp [mem])),step_eq _ _ (small e (by simp)),add_assoc]

theorem sharp : ¬ ∃ read : ℝ → ZMod 9, ∀ (i : ℤ) (y : ℝ), |y-(i:ℝ)|≤1/2 → read y=(i:ZMod 9) := by
  rintro ⟨read,ok⟩
  have a := ok 0 (1/2) (abs_le.mpr ⟨by norm_num,by norm_num⟩)
  have b := ok 1 (1/2) (abs_le.mpr ⟨by norm_num,by norm_num⟩)
  have same : (0:ZMod 9)=1 := by simpa using a.symm.trans b
  exact (by decide : (0:ZMod 9)≠1) same

theorem drift_budget (n : ℕ) (δ B : ℝ) (pos : 0≤δ) :
    (∀ e : Fin n → ℝ, (∀ i, |e i|≤δ) → |∑i,e i|≤B) ↔ (n:ℝ)*δ≤B := by
  constructor
  · intro bound
    simpa [abs_of_nonneg pos,abs_mul] using bound (fun _ => δ) (fun _ => (abs_of_nonneg pos).le)
  · intro bound e allowed
    have hi := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (abs_le.mp (allowed i)).2)
    have lo := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (abs_le.mp (allowed i)).1)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hi lo
    exact abs_le.mpr ⟨by linarith,hi.trans bound⟩

/-- There is exactly one corrective read per station. The amount of
unknown whole-turn drift can independently vary from one read to the next. -/
theorem circuit (j : ℕ) (b : Bool) (offset : Fin (WiringCrossingDefect.cells j*6) → ℝ)
    (turns : Fin (WiringCrossingDefect.cells j*6) → ℤ) (small : ∀i, |offset i|<1/2) :
    let x (i : Fin (WiringCrossingDefect.cells j*6)) : ZMod 9 := (selected (lane i)).toNat
    let es := List.ofFn fun i => Event.mk
      (weight (lane i)*(1-(x i+x (SharingCircle.rot _ i)+x (program j b i)))) (offset i) (turns i)
    es.length=WiringCrossingDefect.cells j*6 ∧ es.foldl step 0=if b then 0 else 3 := by
  let x (i : Fin (WiringCrossingDefect.cells j*6)) : ZMod 9 := (selected (lane i)).toNat
  let event (i : Fin (WiringCrossingDefect.cells j*6)) : Event :=
    ⟨weight (lane i)*(1-(x i+x (SharingCircle.rot _ i)+x (program j b i))),offset i,turns i⟩
  refine ⟨List.length_ofFn,?_⟩
  change (List.ofFn event).foldl step 0=_
  rw [run _ _ (fun e mem => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem; exact small i),zero_add]
  simpa only [List.map_ofFn,List.sum_ofFn,event,Function.comp_apply,x,diagnostic,mismatch] using response j b

end PhysicalPnp.WiringNinePhase.Regeneration
