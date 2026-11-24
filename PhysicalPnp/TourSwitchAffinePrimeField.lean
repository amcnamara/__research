import Mathlib.Algebra.Field.ZMod
import PhysicalPnp.TourSwitchLayers

/-! Two lane facts over a prime field. Nonzero translations visit every
lane. Two affine bijections with the same slope and distinct offsets
admit exactly two perfect matchings in their union. -/
namespace PhysicalPnp.TourSwitchAffinePrime
open Equiv Equiv.Perm

variable {p : ℕ} [Fact p.Prime]

def affine (a b : ZMod p) (ha : a≠0) : Perm (ZMod p) where
  toFun x:=a*x+b
  invFun y:=(y-b)/a
  left_inv x:=by field_simp
  right_inv y:=by field_simp

@[simp] theorem affine_apply (a b : ZMod p) (ha : a≠0) (x : ZMod p) :
    affine a b ha x=a*x+b := rfl

private theorem translate_pow (q : Perm (ZMod p)) (b : ZMod p) (h : ∀x,q x=x+b)
    (x : ZMod p) (k : ℕ) : (q^k) x=x+(k : ZMod p)*b := by
  induction k with
  | zero=>simp
  | succ k ih=>rw [pow_succ',mul_apply,h,ih,Nat.cast_succ]; ring

theorem translate_tour (q : Perm (ZMod p)) (b : ZMod p) (h : ∀x,q x=x+b) (hb : b≠0) :
    q.IsCycleOn Set.univ := by
  refine ⟨q.bijective.bijOn_univ,fun x _ y _=>?_⟩
  let t:=(y-x)/b
  refine ⟨(t.val : ℤ),?_⟩
  rw [zpow_natCast,translate_pow q b h,ZMod.natCast_zmod_val]
  dsimp only [t]
  field_simp

private theorem moved_of_tour (q : Perm (ZMod p)) (h : q.IsCycleOn Set.univ) (x : ZMod p) : q x≠x := by
  obtain ⟨y,hy⟩:=exists_ne x
  exact fun fixed=>hy (((h.2 (Set.mem_univ x) (Set.mem_univ y)).eq_of_left fixed).symm)

theorem affine_cycle_iff (q : Perm (ZMod p)) (a b : ZMod p) (h : ∀x,q x=a*x+b) :
    q.IsCycleOn Set.univ ↔ a=1 ∧ b≠0 := by
  constructor
  · intro tour
    have slope : a=1 := by
      by_contra ha
      have nonzero : 1-a≠0 := sub_ne_zero.mpr (Ne.symm ha)
      apply moved_of_tour q tour (b/(1-a))
      rw [h]
      field_simp
      ring
    refine ⟨slope,fun hb=>?_⟩
    apply moved_of_tour q tour 0
    simp [h,hb]
  · rintro ⟨rfl,hb⟩
    exact translate_tour q b (by simpa using h) hb

theorem alternatives (a b c : ZMod p) (ha : a≠0) (diff : b≠c) (q : Perm (ZMod p)) :
    (∀x,q x=a*x+b ∨ q x=a*x+c) ↔ q=affine a b ha ∨ q=affine a c ha := by
  constructor
  · intro legal
    by_cases all_b : ∀x,q x=a*x+b
    · exact Or.inl (Equiv.ext all_b)
    obtain ⟨x,chosen⟩:=not_forall.mp all_b
    let d:=(c-b)/a
    have nonzero : d≠0 := div_ne_zero (sub_ne_zero.mpr diff.symm) ha
    let r:=affine 1 d (by simp)
    have moves (i : ZMod p) : r i=i+d := by simp [r]
    have single:=translate_tour r d moves nonzero
    have advance (i : ZMod p) (different : q i≠a*i+b) : q (r i)≠a*(r i)+b := by
      have used : q i=a*i+c := (legal i).resolve_left different
      have equal : a*(r i)+b=a*i+c := by
        rw [moves]
        dsimp only [d]
        field_simp
        ring
      intro wrong
      exact moved_of_tour r single i (q.injective (wrong.trans (equal.trans used.symm)))
    apply Or.inr
    apply Equiv.ext
    intro y
    obtain ⟨k,hits⟩:=(single.2 (Set.mem_univ x) (Set.mem_univ y)).exists_nat_pow_eq
    apply (legal y).resolve_left
    rw [←hits]
    clear hits
    induction k with
    | zero=>exact chosen
    | succ k ih=>rw [pow_succ',mul_apply]; exact advance _ ih
  · rintro (rfl|rfl) x
    · exact Or.inl rfl
    · exact Or.inr rfl

end PhysicalPnp.TourSwitchAffinePrime
