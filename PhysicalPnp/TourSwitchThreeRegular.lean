import PhysicalPnp.TourSwitchPresentation

/-! On a ring with at least two layers the raw graph is loop-free and has
exactly two outgoing and two incoming edges at every arbitrarily named vertex. -/
namespace PhysicalPnp.TourSwitchPresentation

open Equiv Equiv.Perm TourSwitchLayers TourSwitchThree
open TourSwitchParse (Matrix Regular neighbors)

private theorem length_two (row : Fin n → Bool) (a b : Fin n) (ne : a ≠ b)
    (mem : ∀ j, row j = true ↔ j=a ∨ j=b) : (neighbors row).length = 2 := by
  have eq : (neighbors row).toFinset = {a,b} := by ext j; simp [mem]
  rw [← List.toFinset_card_of_nodup (TourSwitchParse.neighbors_nodup row), eq]
  simp [ne]

private theorem targets : ∀ (h : Local) (a b : Lane),
    (b ≠ h a ↔ b = first h a ∨ b = second h a) ∧ first h a ≠ second h a := by decide +kernel

theorem regular {m n : ℕ} {A : Matrix n} {e : Fin n ≃ Vertex m} {f : Fin (m+1) → Local}
    (hm : 0<m) (present : Presents A e f) : Regular A := by
  let p := e.symm.permCongr (lift (fun i => first (f i)))
  let q := e.symm.permCongr (lift (fun i => second (f i)))
  have first_step (u : Fin n) : e (p u) = (finRotate _ (e u).1,first (f (e u).1) (e u).2) := by
    simp [p,Equiv.permCongr_apply,lift]
  have second_step (u : Fin n) : e (q u) = (finRotate _ (e u).1,second (f (e u).1) (e u).2) := by
    simp [q,Equiv.permCongr_apply,lift]
  have distinct (u : Fin n) : p u ≠ q u := by
    intro eq
    have same := congrArg Prod.snd ((first_step u).symm.trans ((congrArg e eq).trans (second_step u)))
    exact (targets _ _ 0).2 same
  have row (u v : Fin n) : A u v=true ↔ v=p u ∨ v=q u := by
    rw [present,edge,decide_eq_true_eq,(targets _ _ _).1]
    constructor
    · rintro ⟨h,h'|h'⟩
      · exact Or.inl (e.injective ((Prod.ext h h').trans (first_step u).symm))
      · exact Or.inr (e.injective ((Prod.ext h h').trans (second_step u).symm))
    · rintro (rfl|rfl)
      · rw [first_step]; exact ⟨rfl,Or.inl rfl⟩
      · rw [second_step]; exact ⟨rfl,Or.inr rfl⟩
  let origin := e.symm (0,0)
  refine ⟨by have := origin.isLt; omega, ?_, fun i => length_two _ _ _ (distinct i) (row i), ?_⟩
  · intro i
    rw [present, edge]
    apply decide_eq_false
    rintro ⟨h,_⟩
    rw [finRotate_succ_apply] at h
    have eq : (0 : Fin (m+1)) = 1 := add_left_cancel (a := (e i).1) (by simpa using h)
    have values := congrArg Fin.val eq
    simp [Fin.val_one', Nat.mod_eq_of_lt (show 1<m+1 by omega)] at values
  · intro j
    have diff : p.symm j ≠ q.symm j := by
      intro eq
      apply distinct (p.symm j)
      calc p (p.symm j) = j := p.apply_symm_apply _
           _ = q (p.symm j) := by rw [eq,q.apply_symm_apply]
    apply length_two _ _ _ diff
    intro i
    rw [row]
    exact or_congr (by rw [Equiv.eq_symm_apply]; exact eq_comm) (by rw [Equiv.eq_symm_apply]; exact eq_comm)

end PhysicalPnp.TourSwitchPresentation
