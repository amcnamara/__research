import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Allow one singleton weight to vanish. Work with a normalized
kernel from the start and move each coordinate down by at most two. -/

namespace SignedKernelsOnThirtyTwoLetters

abbrev L := Fin 32
def w (i : L) : ℤ := if i = 31 then 0 else if i.val % 2 = 0 then 1 else -1
def prev (i : L) : L := if i = 0 then 30 else i - 1
def step (i : L) : ℕ := if i = 0 then 2 else 1

theorem shift : ∀ i : L, prev i ≠ i ∧ w (prev i) * w (prev i) = 1 ∧
    (prev i).val = (i.val + 32 - step i) % 32 := by decide

theorem sumWeight : ∑ i, w i = 1 := by
  change (∑ i ∈ Finset.range 32, w ⟨i % 32,Nat.mod_lt _ (by decide)⟩) = 1
  decide

def delta (x i : L) : ℤ :=
  (if i=x then 1 else 0) - (if i=prev x then w x * w (prev x) else 0)

theorem top (x : L) : delta x x = 1 := by
  simp [delta,Ne.symm (shift x).1]

theorem mass (x : L) : ∑ i, w i * delta x i = 0 := by
  simp only [delta,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [show w (prev x) * (w x * w (prev x)) = w x * (w (prev x) * w (prev x)) by ring,
    (shift x).2.1,mul_one,sub_self]

theorem slice (x : L) (f : L → ℤ) (a : ℤ) :
    ∑ i, w i * (f i - a * delta x i) = ∑ i, w i * f i := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  have h : ∑ i, w i * (a * delta x i) = a * ∑ i, w i * delta x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h,mass,mul_zero,sub_zero]

theorem drops (x y z i j k : L) (nz : delta x i * delta y j * delta z k ≠ 0)
    (diff : i ≠ x ∨ j ≠ y ∨ k ≠ z) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 6 ∧
      (i.val+j.val+k.val+m)%32 = (x.val+y.val+z.val)%32 := by
  have one (a b : L) (ne : delta a b ≠ 0) :
      ∃ t : ℕ, (b ≠ a → 1 ≤ t) ∧ t ≤ 2 ∧ (b.val+t)%32 = a.val := by
    by_cases h : b=a
    · exact ⟨0,by simp [h],by decide,by simp [h,Nat.mod_eq_of_lt a.isLt]⟩
    have e : b=prev a := by
      by_contra bad
      exact ne (by simp [delta,h,bad])
    refine ⟨step a,?_,?_,?_⟩
    · unfold step; split <;> simp
    · unfold step; split <;> decide
    · rw [e,(shift a).2.2]
      unfold step
      split <;> omega
  obtain ⟨u,hu,up,ux⟩ := one x i (by intro h; simp [h] at nz)
  obtain ⟨v,hv,vp,vy⟩ := one y j (by intro h; simp [h] at nz)
  obtain ⟨t,ht,tp,tz⟩ := one z k (by intro h; simp [h] at nz)
  refine ⟨u+v+t,?_,by omega,by omega⟩
  rcases diff with h|h|h
  · have := hu h; omega
  · have := hv h; omega
  · have := ht h; omega

#print axioms shift
#print axioms sumWeight
#print axioms top
#print axioms mass
#print axioms slice
#print axioms drops
end SignedKernelsOnThirtyTwoLetters
