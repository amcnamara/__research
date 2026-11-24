import PhysicalPnp.TourSwitchFlagAnchors
import PhysicalPnp.TourSwitchFlagClock

/-! Compile a finite clocked permutation program with shared instruction
bits to an ordinary graph on at most twice as many vertices as its clocked
configuration space. There is exactly one public synchronization constraint
for each row at a named time slot, and none at fixed slots. -/
namespace PhysicalPnp.TourSwitchFlagClock

open Equiv Equiv.Perm TourSwitchLayers
open TourSwitchFlagSplice (OrdinaryTour Stable relative choose)
open TourSwitchFlagSync (Board anchors Agrees)
variable {α : Type*}

def Instruction.name : Instruction k α → Option (Fin k)
  | .fixed _ => none
  | .offer i _ => some i

def full (p : Fin (t+1) → Instruction k α) := lift (fun j => (p j).eval (fun _=>true))
def labels (e : (Fin (t+1) × α) ≃ Fin N) (p : Fin (t+1) → Instruction k α) :
    Vector (Option (Fin k)) N := Vector.ofFn (fun x => (p (e.symm x).1).name)

@[simp] theorem labels_get (e : (Fin (t+1) × α) ≃ Fin N) (p : Fin (t+1) → Instruction k α) (x) :
    (labels e p).get x = (p (e.symm x).1).name := by simp [labels,Vector.get]

def board (e : (Fin (t+1) × α) ≃ Fin N) (p : Fin (t+1) → Instruction k α) : Board N :=
  TourSwitchFlagSync.compile (e.permCongr (clock p)) (e.permCongr (full p)) (anchors (labels e p))

private theorem chosen (e : (Fin (t+1) × α) ≃ Fin N) (p : Fin (t+1) → Instruction k α)
    (F : Fin N → Bool) (bits : Fin k → Bool)
    (stable : Stable (relative (e.permCongr (clock p)) (e.permCongr (full p))) F)
    (read : ∀ i key,(labels e p).get i=some key → F i=bits key) :
    choose (e.permCongr (clock p)) (e.permCongr (full p)) F stable =
      e.permCongr (lift (fun j=>(p j).eval bits)) := by
  apply Equiv.ext
  intro i
  obtain ⟨⟨j,a⟩,rfl⟩ := e.surjective i
  rw [TourSwitchFlagSplice.choose_apply]
  cases h : p j with
  | fixed g =>
    cases F (e (j,a)) <;> simp [Equiv.permCongr_apply,clock,full,lift,h,Instruction.base,Instruction.eval]
  | offer z g =>
    have v := read (e (j,a)) z (by simp [h,Instruction.name])
    rw [v]; cases bit : bits z <;> simp [Equiv.permCongr_apply,clock,full,lift,h,
      Instruction.base,Instruction.eval,bit]

private theorem keep_labels (e : (Fin (t+1) × α) ≃ Fin N) (p : Fin (t+1) → Instruction k α) :
    Stable (relative (e.permCongr (clock p)) (e.permCongr (full p))) (labels e p).get := by
  intro i
  obtain ⟨u,rfl⟩ := e.surjective i
  have inv : (e.permCongr (clock p))⁻¹=e.permCongr ((clock p)⁻¹) := rfl
  have keep : ((clock p)⁻¹ (full p u)).1=u.1 := (finRotate (t+1)).symm_apply_apply _
  simp [relative,mul_apply,inv,Equiv.permCongr_apply,keep]

theorem board_iff (e : (Fin (t+1) × α) ≃ Fin N) (p : Fin (t+1) → Instruction k α) :
    OrdinaryTour (board e p).off (board e p).on ↔
      ∃ bits : Fin k → Bool,(lift (fun j => (p j).eval bits)).IsCycleOn Set.univ := by
  rw [board,TourSwitchFlagSync.compile_iff]
  constructor
  · rintro ⟨F,stable,tied,tour⟩
    obtain ⟨bits,read⟩ := (TourSwitchFlagSync.anchors_iff _ F).1 tied
    rw [chosen e p F bits stable read] at tour
    exact ⟨bits,(TourSwitchPresentation.conjugate_tour e _).1 tour⟩
  · rintro ⟨bits,tour⟩
    let F (i : Fin N) := ((labels e p).get i).any bits
    have stable : Stable (relative (e.permCongr (clock p)) (e.permCongr (full p))) F :=
      fun i => congrArg (fun o : Option (Fin k) => o.any bits) (keep_labels e p i)
    have read (i : Fin N) (key : Fin k) (hit : (labels e p).get i=some key) : F i=bits key := by
      change ((labels e p).get i).any bits=bits key
      rw [hit]; rfl
    refine ⟨F,stable,(TourSwitchFlagSync.anchors_iff _ F).2 ⟨bits,read⟩,?_⟩
    rw [chosen e p F bits stable read]
    exact (TourSwitchPresentation.conjugate_tour e _).2 tour

theorem board_size (e : (Fin (t+1) × α) ≃ Fin N) (p : Fin (t+1) → Instruction k α) :
    (board e p).size ≤ 2*N := by
  have b := TourSwitchFlagSync.compile_size (e.permCongr (clock p)) (e.permCongr (full p)) (anchors (labels e p))
  have a := TourSwitchFlagSync.anchors_length (labels e p)
  unfold board
  omega

end PhysicalPnp.TourSwitchFlagClock
