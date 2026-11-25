import PhysicalPnp.IncidenceBagColorNeutralEnergy
import PhysicalPnp.IncidenceBagColorNeutralOrder

/-! With the source assignment and reference colors fixed, the neutral
helper pattern determines every unmodified row color, even at unselected
positions. The pattern count is therefore an exact microstate count. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Neutral.Fibers
open Std.Sat

def bonds (c : CNF.Clause (Fin n)) (a : Bits n) (h : Local c.length → Palette) :=
  let paint:=Sum.elim (commonColor a) h
  (rowLinks c).countP fun (i,j) => paint i==paint j

theorem bonds_zero (c : CNF.Clause (Fin n)) (a : Bits n) (h : Local c.length → Palette) :
    bonds c a h=0 ↔ Proper (rowLinks c) (Sum.elim (commonColor a) h) := by
  simp [bonds,Proper,List.countP_eq_zero,Prod.forall]

def tags (h : Local m → Palette) : Bits m := fun j=>h (.inr (j,0))==2

private theorem deterministic (x y : Bool) (z u v : Palette) (binary : z≠2)
    (ok : Fits (bitColor x) (bitColor y) z u v) :
    z=bitColor (route (u==2) x y) ∧ (u,v)=helper (u==2) (route (u==2) x y) := by
  revert binary ok
  unfold Fits
  cases x <;> cases y <;> fin_cases z <;> fin_cases u <;> fin_cases v <;> decide

private theorem shape (c : CNF.Clause (Fin n)) (a : Bits n) (h : Local c.length → Palette)
    (ok : Proper (rowLinks c) (Sum.elim (commonColor a) h)) :
    (∀j,h (.inl j)=bitColor (carryValue c a (tags h) j)) ∧
    ∀j,(h (.inr (j,0)),h (.inr (j,1)))=helper (tags h j) (carryValue c a (tags h) j.succ) := by
  obtain ⟨start,_,binary,cell⟩:=(row_spec c _).mp ok
  have node (j : Fin c.length) (x : Bool) (hx : h (.inl j.castSucc)=bitColor x) :=
    deterministic x (a (c.get j).1 == (c.get j).2) (h (.inl j.succ)) (h (.inr (j,0))) (h (.inr (j,1)))
      (binary j.succ) (by simpa only [carry,aux,Sum.elim_inr,Sum.elim_inl,literal_color,hx] using cell j)
  have carried (j) : h (.inl j)=bitColor (carryValue c a (tags h) j) := by
    induction j using Fin.induction with
    | zero =>
      have init : ∀z : Palette,z≠1→z≠2→z=0:=by decide
      exact init _ start (binary _)
    | succ j ih => exact (node j _ ih).1
  exact ⟨carried,fun j=>(node j _ (carried _)).2⟩

abbrev Micro (c : CNF.Clause (Fin n)) (a : Bits n) :=
  {h : Local c.length → Palette // bonds c a h=0}
abbrev Masks (c : CNF.Clause (Fin n)) (a : Bits n) :=
  {t : Bits c.length // output (truthRow c a) t=true}

def project (c : CNF.Clause (Fin n)) (a : Bits n) (h : Micro c a) : Masks c a :=
  ⟨tags h.val,(layout_iff ..).mp ⟨h.val,(bonds_zero ..).mp h.property,fun _=>rfl⟩⟩

noncomputable def correspondence (c : CNF.Clause (Fin n)) (a : Bits n) : Micro c a ≃ Masks c a :=
  Equiv.ofBijective (project c a) (by
    constructor
    · intro u v same
      have eq : tags u.val=tags v.val:=congrArg Subtype.val same
      obtain ⟨uc,uh⟩:=shape _ _ _ ((bonds_zero ..).mp u.property)
      obtain ⟨vc,vh⟩:=shape _ _ _ ((bonds_zero ..).mp v.property)
      rw [eq] at uc uh
      apply Subtype.ext
      funext z
      rcases z with i|⟨j,q⟩
      · exact (uc i).trans (vc i).symm
      · have pair := (uh j).trans (vh j).symm
        fin_cases q
        · exact congrArg Prod.fst pair
        · exact congrArg Prod.snd pair
    · intro t
      obtain ⟨h,proper,same⟩:=(layout_iff ..).mpr t.property
      exact ⟨⟨h,(bonds_zero ..).mpr proper⟩,Subtype.ext (funext same)⟩)

theorem population (c : CNF.Clause (Fin n)) (a : Bits n) :
    Fintype.card (Micro c a)=count (truthRow c a) := by
  rw [Fintype.card_congr (correspondence c a),count_eq]
  exact (Fintype.card_subtype _).trans (layout_count c a)

theorem reordered (w : ℕ) :
    Fintype.card (Micro (Order.front w) (fun _=>true))=1 ∧
    Fintype.card (Micro (Order.back w) (fun _=>true))=2^w := by
  simpa only [population] using Order.counts w

end PhysicalPnp.IncidenceBag.Color.SAT.Neutral.Fibers
