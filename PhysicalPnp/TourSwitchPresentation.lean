import PhysicalPnp.TourSwitchThree
import PhysicalPnp.TourSwitchParse

/-! Recover a layered presentation after arbitrary relabeling. The first
three lane labels come from one switch orbit. Transport by the computed
base matching numbers the remaining layers. -/
namespace PhysicalPnp.TourSwitchPresentation

open Equiv Equiv.Perm TourSwitchLayers TourSwitchThree
open TourSwitchParse (Board Represents Matrix)

/-- An arbitrary permutation of all public vertex labels is allowed. -/
def Presents (A : Matrix n) (e : Fin n ≃ Vertex m) (f : Fin (m+1) → Local) : Prop :=
  ∀ u v, A u v = edge f (e u) (e v)

theorem conjugate_tour {α β : Type*} (e : α ≃ β) (p : Perm α) :
    (e.permCongr p).IsCycleOn Set.univ ↔ p.IsCycleOn Set.univ := by
  have relate (k : ℤ) (u : α) : (e.permCongr p ^ k) (e u) = e ((p ^ k) u) := by
    let conj : Perm α →* Perm β :=
      { toFun := e.permCongr
        map_one' := Equiv.ext (fun v => by simp [Equiv.permCongr_apply])
        map_mul' := fun s t => Equiv.ext (fun v => by simp [Equiv.permCongr_apply, mul_apply]) }
    change (conj p ^ k) (e u) = _
    rw [← map_zpow]
    simp [conj, Equiv.permCongr_apply]
  constructor
  · intro tour
    refine ⟨p.bijective.bijOn_univ, fun u _ v _ => ?_⟩
    obtain ⟨k,eq⟩ := tour.2 (Set.mem_univ (e u)) (Set.mem_univ (e v))
    exact ⟨k,e.injective ((relate k u).symm.trans eq)⟩
  · intro tour
    refine ⟨(e.permCongr p).bijective.bijOn_univ, fun u _ v _ => ?_⟩
    obtain ⟨a,rfl⟩ := e.surjective u
    obtain ⟨b,rfl⟩ := e.surjective v
    obtain ⟨k,eq⟩ := tour.2 (Set.mem_univ a) (Set.mem_univ b)
    exact ⟨k,(relate k a).trans (congrArg e eq)⟩

theorem conjugate_cover {n m : ℕ} {A : Matrix n} {e : Fin n ≃ Vertex m} {f : Fin (m+1) → Local}
    (present : Presents A e f) (p : TourSwitchParse.Perm n) :
    Cover f (e.permCongr p) ↔ TourSwitchParse.Cover A p := by
  constructor
  · intro cover u
    rw [present]
    simpa [Equiv.permCongr_apply] using cover (e u)
  · intro cover v
    obtain ⟨u,rfl⟩ := e.surjective v
    simpa [Equiv.permCongr_apply] using (present u (p u)).symm.trans (cover u)

theorem chart_tour_iff {n m : ℕ} {A : Matrix n} {e : Fin n ≃ Vertex m} {f : Fin (m+1) → Local}
    (present : Presents A e f) :
    Tour f ↔ ∃ p, TourSwitchParse.Cover A p ∧ p.IsCycleOn Set.univ := by
  constructor
  · rintro ⟨p,legal,h⟩
    obtain ⟨q,rfl⟩ := e.permCongr.surjective p
    exact ⟨q,(conjugate_cover present _).1 legal,(conjugate_tour e q).1 h⟩
  · rintro ⟨p,legal,h⟩
    exact ⟨_,(conjugate_cover present _).2 legal,(conjugate_tour e p).2 h⟩

/-- Starting at any layer, the lane permutations multiply in encounter order. -/
def ride (g : Fin (m+1) → Local) (start : Fin (m+1)) : ℕ → Local
  | 0 => 1
  | t+1 => g (start + (t : Fin (m+1))) * ride g start t

theorem follow (g : Fin (m+1) → Local) (start : Fin (m+1)) (a : Lane) (t : ℕ) :
    (lift g ^ t) (start,a) = (start + (t : Fin (m+1)), ride g start t a) := by
  induction t with
  | zero => simp [ride]
  | succ t ih =>
    rw [pow_succ', mul_apply, ih]
    change (finRotate (m+1) _, _) = _
    simp only [finRotate_succ_apply, Nat.cast_succ, add_assoc, ride, mul_apply]

private def enumerate (d : Local) (a : Lane) (j : Lane) := (d^j.val) a

private theorem enumeration : ∀ (d : Local) (a : Lane), (∀ b, d b ≠ b) →
    Function.Bijective (enumerate d a) := by decide +kernel

private theorem powers {α β : Type*} (p : Perm α) (q : Perm β) (e : α → β)
    (h : ∀ u, e (p u) = q (e u)) (t : ℕ) (u : α) : e ((p^t) u) = (q^t) (e u) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ', mul_apply, h, ih, pow_succ', mul_apply]

theorem recover_addresses {B : Board n} (raw : Represents B A) (e : Fin n ≃ Vertex m)
    (f : Fin (m+1) → Local) (present : Presents A e f) (r : Fin n) :
    let addr := fun v : Vertex m => (B.base^v.1.val) ((B.switch^v.2.val) r)
    Function.Bijective addr ∧ ∃ h : Fin (m+1) → Local, ∀ u v, A (addr u) (addr v) = edge h u v := by
  intro addr
  have other : TourSwitchParse.Cover A (B.base*B.switch) := fun i => (raw i _).2 (Or.inr rfl)
  obtain ⟨g,hg,_⟩ := extract ((conjugate_cover present _).2 (TourSwitchParse.base_cover raw))
  obtain ⟨h,hh,_⟩ := extract ((conjugate_cover present _).2 other)
  have base (u) : e (B.base u) = lift g (e u) := by
    simpa [Equiv.permCongr_apply] using Equiv.congr_fun hg (e u)
  have alt (u) : e (B.base (B.switch u)) = lift h (e u) := by
    simpa [Equiv.permCongr_apply, mul_apply] using Equiv.congr_fun hh (e u)
  let d (i) : Local := (g i)⁻¹ * h i
  have changeLane (u) : e (B.switch u) = ((e u).1, d (e u).1 (e u).2) := by
    apply (lift g).injective
    rw [←base, alt]
    simp [lift,d,mul_apply]
  have deranged (i) (a : Lane) : d i a ≠ a := by
    obtain ⟨u,hu⟩ := e.surjective (i,a)
    intro fixed
    apply B.moves u
    apply e.injective
    rw [changeLane,hu]; exact Prod.ext rfl fixed
  let start := (e r).1
  let home := (e r).2
  let labels : Local := Equiv.ofBijective (enumerate (d start) home) (enumeration _ _ (deranged start))
  have spin (t : ℕ) : e ((B.switch^t) r) = (start, (d start ^ t) home) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', mul_apply, changeLane, ih, pow_succ', mul_apply]
      rfl
  let lanes (i : Fin (m+1)) : Local := ride g start i.val * labels
  let rotate : Perm (Fin (m+1)) := Equiv.addLeft start
  let reindex : Perm (Vertex m) := Equiv.prodShear rotate lanes
  have key (v : Vertex m) : e (addr v) = reindex v := by
    rcases v with ⟨i,j⟩
    change e ((B.base ^ i.val) ((B.switch ^ j.val) r)) = (start+i,lanes i j)
    rw [powers _ _ e base, spin, follow, Fin.cast_val_eq_self]
    rfl
  have bij : Function.Bijective addr := by
    have eq : addr = fun v => e.symm (reindex v) := funext fun v => e.apply_eq_iff_eq.mp (by simp [key])
    rw [eq]; exact e.symm.bijective.comp reindex.bijective
  refine ⟨bij, fun i => (lanes (finRotate (m+1) i))⁻¹ * f (rotate i) * lanes i, ?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [present, key, key]
  unfold edge
  congr 1
  apply propext
  change (start+j = finRotate (m+1) (start+i) ∧ lanes j b ≠ f (start+i) (lanes i a)) ↔ _
  simp only [finRotate_succ_apply, add_assoc, add_right_inj, mul_apply]
  constructor
  · rintro ⟨rfl,ne⟩
    exact ⟨rfl,fun eq => ne (by simpa using congrArg (lanes (i+1)) eq)⟩
  · rintro ⟨rfl,ne⟩
    exact ⟨rfl,fun eq => ne (by simpa using congrArg (lanes (i+1)).symm eq)⟩

end PhysicalPnp.TourSwitchPresentation
