import PhysicalPnp.WiringCrossed

/-! Multiply the two boundary-channel weights in F₅. Local five-adic
unit parts preserve feasible channels across products. The anisotropic
quadratic u²−2v² prevents the two channels from cancelling each other. -/
namespace PhysicalPnp.WiringCrossed

open SharingCircle

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def choices (π : Order 12) (b : Bool) : Finset BlockBits :=
  Finset.univ.filter fun x=>x 0=b ∧ Local π x b

def count (π : Order 12) (b : Bool) := (choices π b).card

theorem choice_iff (π : Order 12) (b : Bool) : 0<count π b ↔ ∃x : BlockBits,x 0=b ∧ Local π x b := by
  simp [count,choices,Finset.card_pos,Finset.Nonempty]

def join (x : Fin k → BlockBits) (i : Fin (12*k)) :=
  let p := (addresses k).symm i
  x p.1 p.2

@[simp] theorem join_pos (x : Fin k→BlockBits) (j : Fin k) (s : Fin 12) : join x (pos j s)=x j s := by
  change x ((addresses k).symm ((addresses k) (j,s))).1 ((addresses k).symm ((addresses k) (j,s))).2=_
  rw [Equiv.symm_apply_apply]

theorem constant_boundary (v : Fin k→Bool) (same : ∀j,v (rot k j)=v j) : ∃ b,∀j,v j=b := by
  cases k with
  | zero => exact ⟨false,fun j=>Fin.elim0 j⟩
  | succ n =>
    refine ⟨v 0,?_⟩
    rintro ⟨j,inside⟩
    induction j with
    | zero => rfl
    | succ j ih =>
      have jj : j<n := by omega
      have eq := same ⟨j,by omega⟩
      rw [show rot (n+1) ⟨j,by omega⟩ = ⟨j+1,by omega⟩ from finRotate_of_lt jj] at eq
      exact eq.trans (ih (by omega))

theorem channel_iff (ps : Program k) : HistoryCNF.BinarySAT (file ps) ↔
    ∃b : Bool,∀j,0<count (ps j) b := by
  rw [file,word_iff]
  constructor
  · rintro ⟨a,ok⟩
    have parts := (sections ps a).mp ok
    obtain ⟨b,first⟩:=constant_boundary (fun j=>sectionBits a j 0)
      (fun j=>conserve (ps j) _ _ (parts j))
    exact ⟨b,fun j=>(choice_iff _ _).mpr ⟨sectionBits a j,first j,by simpa [first] using parts j⟩⟩
  · rintro ⟨b,live⟩
    choose xs left ok using fun j=>(choice_iff (ps j) b).mp (live j)
    refine ⟨join xs,(sections _ _).mpr (fun j=>?_)⟩
    have sec (h : Fin k) : sectionBits (join xs) h=xs h := funext (join_pos xs h)
    simpa only [sec,left] using ok j

def unit (m : ℕ) : WiringCurve.Five.Scalar :=
  if m=0 then 0 else if 5∣m then unit (m/5) else m
termination_by m
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem unit_zero (m : ℕ) : unit m=0 ↔ m=0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases zero : m=0
    · subst m; rw [unit]; simp
    by_cases factor : 5∣m
    · rw [unit,if_neg zero,if_pos factor,ih _ (Nat.div_lt_self (by omega) (by decide))]
      have big : 5≤m := Nat.le_of_dvd (by omega) factor
      omega
    · rw [unit,if_neg zero,if_neg factor,ZMod.natCast_zmod_eq_zero_iff_dvd]
      simp [factor,zero]

def channel (ps : Program k) (b : Bool) : WiringCurve.Five.Scalar := ∏j,unit (count (ps j) b)

theorem channel_live (ps : Program k) (b : Bool) : channel ps b≠0 ↔ ∀j,0<count (ps j) b := by
  rw [channel,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,true_implies,ne_eq,unit_zero,Nat.pos_iff_ne_zero]

def coefficient (ps : Program k) := (channel ps false)^2-2*(channel ps true)^2

private theorem norm_nonzero : ∀u v : WiringCurve.Five.Scalar, u^2-2*v^2≠0 ↔ u≠0 ∨ v≠0 := by
  decide +kernel

theorem coefficient_iff (ps : Program k) : coefficient ps≠0 ↔ HistoryCNF.BinarySAT (file ps) := by
  rw [coefficient,norm_nonzero,channel_live,channel_live,channel_iff]
  constructor
  · intro h
    exact h.elim (fun lo=>⟨false,lo⟩) (fun hi=>⟨true,hi⟩)
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h

theorem curve_iff (ps : Program k) : WiringCurve.Five.trace (coefficient ps)≠0 ↔
    HistoryCNF.BinarySAT (file ps) := (not_congr (WiringCurve.Five.zero_iff _)).trans (coefficient_iff ps)

theorem projective_iff (ps : Program k) : Nat.card (WiringCurve.Five.curve (coefficient ps)).toProjective.Point≠6 ↔
    HistoryCNF.BinarySAT (file ps) := by
  rw [←curve_iff,WiringCurve.Five.projective_count,WiringCurve.Five.trace]
  omega

end PhysicalPnp.WiringCrossed
