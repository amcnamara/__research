import PhysicalPnp.SharingCircleShape
import PhysicalPnp.SharingCircleSize

/-! Eliminate the two private bits at every copy junction of the
explicit exact-one circle. A selected data bit has one extension and
an unselected one has two, independently at all sites. -/
namespace PhysicalPnp.WiringCurve

open SharingCircle
open Std.Sat
abbrev Data (n : ℕ) := Fin n→Bool
abbrev Full (e σ : Order n) := {x : Site n→Bool // (formula e σ).eval x=true}
abbrev Core (e σ : Order n) := {a : Data n // Reduced e σ a}
abbrev Off (a : Data n) := {i : Fin n // a i=false}

instance (e σ : Order n) (a : Data n) : Decidable (Reduced e σ a) :=
  inferInstanceAs (Decidable (∀i,(a i).toNat+(a (e i)).toNat+(a (σ i)).toNat=1))

private def filled (a : Data n) (h : Off a→Bool) (u : Site n) := match u.2.val with
  | 0 | 1=>a u.1
  | 2=>if p:a u.1=false then h ⟨u.1,p⟩ else false
  | _=>if p:a u.1=false then !(h ⟨u.1,p⟩) else false

private theorem filled_ok (a : Core e σ) (h : Off a.val→Bool) : Checks e σ (filled a.val h) := by
  rintro ⟨i,j⟩
  fin_cases j
  · exact a.property i
  all_goals
    unfold Triple.Holds
    simp only [triple,data,copy,left,right,filled]
    by_cases off:a.val i=false
    · simp [off];cases h ⟨i,off⟩ <;> rfl
    · simp [off,Bool.eq_true_of_not_eq_false off]

private def reduce (x : Full e σ) : Core e σ :=
  ⟨x.val ∘ data,reduced_of_checks _ ((eval_iff ..).mp x.property)⟩

def factorEquiv (e σ : Order n) : Full e σ ≃ Σa : Core e σ,Off a.val→Bool where
  toFun x:=⟨reduce x,fun i=>x.val (left i.val)⟩
  invFun x:=⟨filled x.1.val x.2,(eval_iff ..).mpr (filled_ok x.1 x.2)⟩
  left_inv x:=by
    apply Subtype.ext;funext u;obtain ⟨i,j⟩:=u
    have ok:=(eval_iff ..).mp x.property
    have parents:=ok (i,1)
    change (x.val (data i)).toNat+(x.val (left i)).toNat+(x.val (right i)).toNat=1 at parents
    fin_cases j
    · rfl
    · exact (equal_copies _ ok i).symm
    · change (if x.val (data i)=false then x.val (left i) else false)=x.val (left i)
      cases hd:x.val (data i) <;> cases hl:x.val (left i) <;> cases hr:x.val (right i) <;> simp_all
    · change (if x.val (data i)=false then !(x.val (left i)) else false)=x.val (right i)
      cases hd:x.val (data i) <;> cases hl:x.val (left i) <;> cases hr:x.val (right i) <;> simp_all
  right_inv x:=by
    obtain ⟨a,h⟩:=x
    apply congrArg (Sigma.mk a)
    funext i
    change (if p:a.val i.val=false then h ⟨i.val,p⟩ else false)=h i
    have hi : a.val i.val=false:=i.property
    rw [dif_pos hi]
    exact congrArg h (Subtype.ext rfl)

theorem data_ons (a : Data n) : ∑i,(a i).toNat=(Finset.univ.filter (fun i=>a i=true)).card := by
  have f (i : Fin n) : (a i).toNat=if a i=true then 1 else 0:=by cases a i <;> rfl
  simp [f]

theorem off_count {e σ : Order n} (a : Core e σ) : Fintype.card (Off a.val)=n-n/3 := by
  have total:=Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.univ) (fun i=>a.val i=true)
  have on_:=conservation e σ a.val a.property
  rw [data_ons] at on_
  simp only [Bool.not_eq_true,Finset.card_univ,Fintype.card_fin] at total
  change Fintype.card {i // a.val i=false}=_
  rw [Fintype.card_subtype]
  omega

theorem full_count (e σ : Order n) : Fintype.card (Full e σ)=Fintype.card (Core e σ)*2^(n-n/3) := by
  rw [Fintype.card_congr (factorEquiv e σ),Fintype.card_sigma]
  simp [Fintype.card_fun,off_count]

theorem coded_count (e σ : Order n) :
    Fintype.card {a : Fin (n*4)→Bool // (coded e σ).eval a=true}=Fintype.card (Full e σ) := by
  apply Fintype.card_congr
  exact {
    toFun := fun a=>⟨a.val ∘ finProdFinEquiv,by simpa only [coded,CNF.eval_relabel] using a.property⟩
    invFun := fun a=>⟨a.val ∘ finProdFinEquiv.symm,by
      rw [coded,CNF.eval_relabel,show (a.val ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv=a.val from
        funext fun i=>congrArg a.val (finProdFinEquiv.symm_apply_apply i)]
      exact a.property⟩
    left_inv := fun a=>Subtype.ext (funext fun i=>congrArg a.val (finProdFinEquiv.apply_symm_apply i))
    right_inv := fun a=>Subtype.ext (funext fun i=>congrArg a.val (finProdFinEquiv.symm_apply_apply i)) }

end PhysicalPnp.WiringCurve
