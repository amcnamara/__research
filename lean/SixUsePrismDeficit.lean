import PrismDeficit

namespace SixUsePrismDeficit
open Finset PrismDeficit

variable {ι : Type*} [DecidableEq ι]

/-- Independent subsets of U using the closed neighborhoods C. -/
def moves (C : ι → Finset ι) (U : Finset ι) :=
  U.powerset.filter fun S => ∀ i ∈ S, ∀ j ∈ S, j ∈ C i → j = i

private theorem ordered (n k : ℕ) :
    (∏ i ∈ range k, (6*n - i*6)) = 6^k * n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,ih,pow_succ,Nat.descFactorial_succ,Nat.mul_comm k 6,
        ← Nat.mul_sub_left_distrib]
    ring

theorem multiple (C : ι → Finset ι) (U : Finset ι) (n : ℕ)
    (self : ∀ x ∈ U, x ∈ C x)
    (sym : ∀ x ∈ U, ∀ y ∈ U, x ∈ C y → y ∈ C x)
    (deg : ∀ x ∈ U, (C x).card ≤ 6)
    (size : U.card = 6*n) : 7^n ≤ (moves C U).card := by
  have one (k : ℕ) : 6^k*n.choose k ≤
      ((moves C U).filter (fun s => s.card = k)).card := by
    have h := falling C U 5 k self sym deg
    rw [size,show 5+1=6 by rfl,ordered,Nat.descFactorial_eq_factorial_mul_choose,
        Nat.mul_comm k.factorial, ← mul_assoc] at h
    refine (Nat.le_of_mul_le_mul_right h k.factorial_pos).trans (card_le_card ?_)
    intro S hS
    obtain ⟨a,b⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp a).1,b⟩,
      (mem_powersetCard.mp a).2⟩
  rw [show 7=6+1 by rfl,add_pow]
  simp only [one_pow,mul_one,Nat.cast_id]
  refine (sum_le_sum (s:=range (n+1)) (fun k _ => one k)).trans ?_
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

def six (C : ι → Finset ι) (j : Fin 6 × ι) : Finset (Fin 6 × ι) :=
  {j.1} ×ˢ C j.2

theorem copies (C : ι → Finset ι) (U : Finset ι)
    (self : ∀ x ∈ U, x ∈ C x)
    (sym : ∀ x ∈ U, ∀ y ∈ U, x ∈ C y → y ∈ C x)
    (deg : ∀ x ∈ U, (C x).card ≤ 6) :
    7^U.card ≤ (moves C U).card^6 := by
  let V := (univ : Finset (Fin 6)) ×ˢ U
  have lo : 7^U.card ≤ (moves (six C) V).card := by
    apply multiple
    · rintro ⟨j,x⟩ hx
      exact mem_product.mpr ⟨mem_singleton_self _,self _ (mem_product.mp hx).2⟩
    · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy h
      obtain ⟨a,b⟩ := mem_product.mp h
      exact mem_product.mpr ⟨mem_singleton.mpr (mem_singleton.mp a).symm,
        sym x (mem_product.mp hx).2 y (mem_product.mp hy).2 b⟩
    · rintro ⟨i,x⟩ hx
      simpa [six] using deg x (mem_product.mp hx).2
    · simp [V]
  let f (S : ↥(moves (six C) V)) (i : Fin 6) : ↥(moves C U) :=
    ⟨U.filter fun x => (i,x) ∈ S.val, by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩
      intro x hx y hy h
      have eq := (mem_filter.mp S.property).2 (i,x) (mem_filter.mp hx).2
        (i,y) (mem_filter.mp hy).2 (mem_product.mpr ⟨mem_singleton_self _,h⟩)
      exact congrArg Prod.snd eq⟩
  have inj : Function.Injective f := by
    intro S T h
    apply Subtype.ext
    ext ⟨i,x⟩
    have h' := congrArg Subtype.val (congrFun h i)
    have mem (A : ↥(moves (six C) V)) :
        x ∈ (f A i).val ↔ (i,x) ∈ A.val := by
      apply mem_filter.trans
      exact and_iff_right_of_imp fun e =>
        (mem_product.mp ((mem_powerset.mp (mem_filter.mp A.property).1) e)).2
    rw [← mem S, ← mem T, h']
  have hi := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Fintype.card_coe] at hi
  exact lo.trans hi

/-- Remove at least as many isolated sites as high-degree exceptions.
The two graphs may be represented by their tagged disjoint union U. -/
theorem paired (C : ι → Finset ι) (U R I : Finset ι)
    (self : ∀ x ∈ U, x ∈ C x)
    (sym : ∀ x ∈ U, ∀ y ∈ U, x ∈ C y → y ∈ C x)
    (low : ∀ x ∈ R, (C x).card ≤ 6)
    (iso : ∀ x ∈ I, ∀ y ∈ U, y ∈ C x → y = x)
    (rsub : R ⊆ U) (isub : I ⊆ U) (dis : Disjoint R I)
    (size : U.card ≤ R.card + 2*I.card) :
    7^U.card ≤ (moves C U).card^6 := by
  have lo := copies C R (fun x hx => self x (rsub hx))
    (fun x hx y hy => sym x (rsub hx) y (rsub hy)) low
  have hi : (moves C R).card * 2^I.card ≤ (moves C U).card := by
    rw [← card_powerset, ← card_product]
    apply card_le_card_of_injOn (fun z => z.1 ∪ z.2)
    · rintro ⟨s,t⟩ h
      obtain ⟨hs,ht⟩ := mem_product.mp h
      obtain ⟨rs,hgood⟩ := mem_filter.mp hs
      have hr := (mem_powerset.mp rs).trans rsub
      have hi := (mem_powerset.mp ht)
      have sub := union_subset hr (hi.trans isub)
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr sub, ?_⟩
      intro x hx y hy e
      rcases mem_union.mp hx with xs | xt
      · rcases mem_union.mp hy with ys | yt
        · exact hgood x xs y ys e
        · exact (iso y (hi yt) x (sub hx) (sym y (sub hy) x (sub hx) e)).symm
      · exact iso x (hi xt) y (sub hy) e
    · have recover (s t : Finset ι) (h : (s,t) ∈ moves C R ×ˢ I.powerset) :
          ((s ∪ t) ∩ R, (s ∪ t) ∩ I) = (s,t) := by
        obtain ⟨hs, ht⟩ := mem_product.mp h
        have sr := mem_powerset.mp (mem_filter.mp hs).1
        have ti := mem_powerset.mp ht
        have d := disjoint_left.mp dis
        apply Prod.ext
        · ext x
          simp only [mem_inter,mem_union]
          exact ⟨fun ⟨e,r⟩ => e.resolve_right fun h => d r (ti h),
            fun h => ⟨Or.inl h,sr h⟩⟩
        · ext x
          simp only [mem_inter,mem_union]
          exact ⟨fun ⟨e,i⟩ => e.resolve_left fun h => d (sr h) i,
            fun h => ⟨Or.inr h,ti h⟩⟩
      rintro ⟨s,t⟩ h ⟨s',t'⟩ h' e
      change s ∪ t = s' ∪ t' at e
      rw [← recover s t h, ← recover s' t' h', e]
  calc
    7^U.card ≤ 7^(R.card+2*I.card) := Nat.pow_le_pow_right (by decide) size
    _ ≤ ((moves C R).card * 2^I.card)^6 := by
      rw [pow_add, pow_mul, mul_pow, ← pow_mul 2 I.card 6, mul_comm I.card, pow_mul 2 6]
      exact Nat.mul_le_mul lo (Nat.pow_le_pow_left (by decide : 7^2 ≤ 2^6) I.card)
    _ ≤ _ := Nat.pow_le_pow_left hi _

theorem lower {w a b u d : ℕ} (words : a+b ≤ w)
    (count : 7^u ≤ (a*b)^6) (deficit : d ≤ u) :
    2^12*7^d ≤ w^12 := by
  have h : 4 * (a*b) ≤ w^2 := by nlinarith [sq_nonneg (a-b : ℤ), sq_nonneg (b-a : ℤ)]
  have m := Nat.pow_le_pow_left h 6
  rw [mul_pow,← pow_mul] at m
  apply le_trans _ m
  exact Nat.mul_le_mul (by decide) ((Nat.pow_le_pow_right (by decide) deficit).trans count)

/-- If some certified words coincide, every primary can move at least
at one constant. Five extra available moves absorb the factor of two. -/
theorem overlap {w a b u d : ℕ} (left : a ≤ w) (right : b ≤ w)
    (count : 7^u ≤ (a*b)^6) (surplus : 5+d ≤ u) :
    2^12*7^d ≤ w^12 := by
  calc
    2^12*7^d ≤ 7^5*7^d := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 7^u := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) surplus
    _ ≤ (a*b)^6 := count
    _ ≤ (w*w)^6 := Nat.pow_le_pow_left (Nat.mul_le_mul left right) _
    _ = _ := by ring

#print axioms overlap
#print axioms copies
#print axioms paired
#print axioms lower

end SixUsePrismDeficit
