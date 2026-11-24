import PhysicalPnp.TourSwitchParseCovers

/-! A Boolean choice at each orbit representative gives a unique cycle cover.
The inverse reads whether the cover changed the base edge at that source. -/
namespace PhysicalPnp.TourSwitchParse
variable {n : ℕ} {B : Board n} {A : Matrix n}

abbrev Directory.Root (D : Directory B) := ↥D.roots.toFinset

def Directory.atRoot (D : Directory B) (i : Fin n) : D.Root :=
  ⟨D.root i,List.mem_toFinset.mpr ((D.mem_roots _).mpr (D.root_root i))⟩

@[simp] theorem Directory.atRoot_next (D : Directory B) (i : Fin n) :
    D.atRoot (B.switch i)=D.atRoot i := Subtype.ext (D.root_next _)

@[simp] theorem Directory.atRoot_prev (D : Directory B) (i : Fin n) :
    D.atRoot (B.switch.symm i)=D.atRoot i := Subtype.ext (D.root_prev _)

@[simp] theorem Directory.atRoot_self (D : Directory B) (r : D.Root) : D.atRoot r=r :=
  Subtype.ext ((D.mem_roots _).mp (List.mem_toFinset.mp r.property))

def Directory.action (D : Directory B) (select : D.Root→Bool) : Perm n where
  toFun i := if select (D.atRoot i) then B.switch i else i
  invFun i := if select (D.atRoot i) then B.switch.symm i else i
  left_inv i := by cases h:select (D.atRoot i) <;> simp [h]
  right_inv i := by cases h:select (D.atRoot i) <;> simp [h]

private theorem action_legal (D : Directory B) (spec : Represents B A) (select : D.Root→Bool) :
    Cover A (B.base*D.action select) := by
  intro i
  apply (spec ..).mpr
  cases h:select (D.atRoot i) <;> simp [Directory.action,Equiv.Perm.mul_apply,h]

def Directory.coverEquiv (D : Directory B) (spec : Represents B A) :
    {p : Perm n // Cover A p} ≃ (D.Root→Bool) where
  toFun v r := decide (v.val r≠B.base r)
  invFun select := ⟨B.base*D.action select,action_legal D spec select⟩
  left_inv v := by
    let t : Perm n := v.val.trans B.base.symm
    have fixed (i : Fin n) : (t i=i) ↔ v.val i=B.base i := B.base.symm_apply_eq
    have choice i : t i=i ∨ t i=B.switch i := by
      rcases (spec ..).mp (v.property i) with yes|yes <;> simp [t,yes]
    apply Subtype.ext
    apply Equiv.ext
    intro i
    let r := D.atRoot i
    have same : B.switch.SameCycle i r := (D.same ..).mpr (D.root_root i).symm
    have moved := moved_same B t choice same
    have orig : B.base (t i)=v.val i := B.base.apply_symm_apply _
    change B.base (if decide (v.val r≠B.base r) then B.switch i else i)=v.val i
    by_cases h : t i=i
    · have hr : v.val r=B.base r := (fixed _).mp (by_contra fun hh=>moved.mpr hh h)
      simp [hr,←orig,h]
    · have hr : v.val r≠B.base r := fun he=>moved.mp h ((fixed _).mpr he)
      simp [hr,←orig,(choice i).resolve_left h]
  right_inv select := by
    funext r
    cases h:select r <;> simp [Equiv.Perm.mul_apply,Directory.action,h,B.moves]

theorem Directory.cover_count (D : Directory B) (spec : Represents B A) :
    Nat.card {p : Perm n // Cover A p}=2^D.roots.length := by
  rw [Nat.card_congr (D.coverEquiv spec),Nat.card_eq_fintype_card]
  simp only [Fintype.card_fun,Fintype.card_bool,Directory.Root,Fintype.card_coe,
    List.toFinset_card_of_nodup D.roots_nodup]

theorem cover_count (spec : Represents B A) :
    Nat.card {p : Perm n // Cover A p}=2^(B.large.length+B.small.length) := by
  rw [B.directory.cover_count spec]
  congr 1
  have split := (List.filter_append_perm (short B) B.directory.roots).length_eq
  simpa [Board.large,Board.small,Directory.large,Directory.small,Directory.shortSites,Directory.longSites,
    add_comm] using split.symm

end PhysicalPnp.TourSwitchParse
