import Std

namespace ProductFromRepeatedSupport

variable {ι : Type}
abbrev Point (ι : Type) := ι → Bool
abbrev Row (ι : Type) := Point ι → Bool

def plus (x y : Point ι) : Point ι := fun i => xor (x i) (y i)
def origin : Point ι := fun _ => false
def delta (s : Point ι) (f : Row ι) (x : Point ι) := xor (f x) (f (plus x s))
def affine (f : Row ι) := ∀ s x, delta s f x = delta s f origin
def quadratic (f : Row ι) := ∀ s, affine (delta s f)
def mul (a b : Row ι) : Row ι := fun x => a x && b x

def polar (f : Row ι) (s t : Point ι) := xor (delta s f origin) (delta s f t)
def repeated (f : Row ι) :=
  ∀ s t x, (f x && f (plus x s) && polar f s t) = false

private theorem equal_of_diff {a b : Bool} (h : xor a b = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem product_test {a b : Row ι} (ha : affine a) (hb : affine b) :
    repeated (mul a b) := by
  intro s t x
  by_cases hh : (mul a b x && mul a b (plus x s)) = true
  · simp only [mul, Bool.and_eq_true] at hh
    have keep : ∀ (f : Row ι), affine f → f x = true → f (plus x s) = true →
        ∀ y, f y = f (plus y s) := by
      intro f hf u v y
      apply equal_of_diff
      change delta s f y = false
      rw [hf s y, ← hf s x]
      simp [delta,u,v]
    have h : ∀ y, delta s (mul a b) y = false := by
      intro y
      unfold delta mul
      rw [← keep a ha hh.1.1 hh.2.1 y, ← keep b hb hh.1.2 hh.2.2 y]
      simp
    simp [polar,h]
  · rw [Bool.eq_false_iff.mpr hh]
    rfl

theorem polar_factors {f : Row ι} (hq : quadratic f) (h : repeated f)
    {s t : Point ι} (p : polar f s t = true) :
    ∀ x, f x = mul (delta s f) (delta t f) x := by
  intro x
  have cross : xor (delta s f x) (delta s f (plus x t)) = true := by
    change delta t (delta s f) x = true
    rw [hq s t x]
    have z : plus origin t = t := by funext i; simp [plus,origin]
    simpa only [delta,z] using p
  have kill (y : Point ι) : (f y && f (plus y s)) = false := by
    simpa [p] using h s t y
  have scalar : ∀ a b c d : Bool, xor (xor a b) (xor c d) = true →
      (a && b) = false → (c && d) = false → a = (xor a b && xor a c) := by decide
  exact scalar _ _ _ _ cross (kill x) (kill (plus x t))

theorem criterion {f : Row ι} (hq : quadratic f) :
    repeated f ↔ ∃ a b, affine a ∧ affine b ∧ f = mul a b := by
  constructor
  · intro h
    by_cases hp : ∃ s t, polar f s t = true
    · obtain ⟨s,t,p⟩ := hp
      exact ⟨_,_,hq s,hq t,funext (polar_factors hq h p)⟩
    · have lin : affine f := by
        intro s x
        symm
        exact equal_of_diff (Bool.eq_false_iff.mpr (fun e => hp ⟨s,x,e⟩))
      exact ⟨f,fun _ => true,lin,fun _ _ => rfl,by funext; simp [mul]⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact product_test ha hb

#print axioms product_test
#print axioms polar_factors
#print axioms criterion
end ProductFromRepeatedSupport
