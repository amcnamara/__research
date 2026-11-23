import PhysicalPnp.BathCalibration

/-! What global spin reversal permits an observer to learn. Fixing one spin
is a change of variables for reversal-invariant observables in a finite system. -/

namespace PhysicalPnp.SpinFlip

def flip (x : V → Bool) : V → Bool := fun v => !(x v)

@[simp] theorem flip_twice (x : V → Bool) : flip (flip x)=x := funext (fun _ => Bool.not_not _)

theorem mismatch (a b : Bool) : HotChain.mismatch (!a) (!b)=HotChain.mismatch a b := by
  cases a <;> cases b <;> rfl

theorem path (n : ℕ) (l r : Bool) (x : HotChain.Spins n) :
    HotChain.energy n (!l) (!r) (flip x) = HotChain.energy n l r x := by
  induction n generalizing l with
  | zero => exact mismatch _ _
  | succ n ih =>
    change HotChain.mismatch (!l) (!(x 0)) + HotChain.energy n (!(x 0)) (!r) (flip (Fin.tail x)) = _
    rw [mismatch,ih]
    rfl

def spinEquiv (V : Type*) : (V→Bool) ≃ (V→Bool) := ⟨flip,flip,flip_twice,flip_twice⟩

variable {A K : Type*} [Fintype A] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- An observable that changes sign under an energy-preserving permutation has
exactly equal true and false probabilities. Every absolute spin has this behavior. -/
theorem half [Nonempty A] (rotation : A ≃ A) (lit : A → Bool) (mass : A → K)
    (opposite : ∀ s, lit (rotation s)= !(lit s)) (fixed : ∀ s, mass (rotation s)=mass s)
    (positive : ∀ s, 0<mass s) : BathCalibration.probability lit mass=1/2 := by
  let yes := ∑ s, if lit s then mass s else 0
  let no := ∑ s, if lit s then 0 else mass s
  have pair : yes=no := by
    rw [show yes = ∑ s, (if lit (rotation s) then mass (rotation s) else 0) from
      (rotation.sum_comp (fun s => if lit s then mass s else 0)).symm]
    apply Finset.sum_congr rfl
    intro s _
    rw [opposite,fixed]
    cases lit s <;> rfl
  have total : yes+no=∑ s, mass s := by
    rw [show yes+no = ∑ s, ((if lit s then mass s else 0)+(if lit s then 0 else mass s)) from
      Finset.sum_add_distrib.symm]
    apply Finset.sum_congr rfl
    intro s _
    cases lit s <;> simp
  have pos : 0<∑ s, mass s := Finset.sum_pos (fun s _ => positive s) Finset.univ_nonempty
  change yes/(∑ s, mass s)=1/2
  apply (div_eq_iff pos.ne').mpr
  linarith

abbrev Pinned (ref : A → Bool) := {s : A // ref s=false}

def coordinates (reverse : A → A) (twice : Function.Involutive reverse) (ref : A → Bool)
    (opposite : ∀ s, ref (reverse s)= !(ref s)) : (Bool × Pinned ref) ≃ A where
  toFun z := if z.1 then reverse z.2.val else z.2.val
  invFun s := (ref s,⟨if ref s then reverse s else s,by cases h : ref s <;> simp [h,opposite]⟩)
  left_inv := by rintro ⟨b,s,h⟩; cases b <;> simp [h,opposite,twice s]
  right_inv s := by cases h : ref s <;> simp [h,twice s]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_pinned (reverse : A→A) (twice : Function.Involutive reverse) (ref : A→Bool)
    (opposite : ∀ s, ref (reverse s)= !(ref s)) (f : A → K) (invariant : ∀ s, f (reverse s)=f s) :
    (∑ s, f s)=2*∑ s : Pinned ref, f s.val := by
  rw [← (coordinates reverse twice ref opposite).sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [coordinates,Equiv.coe_fn_mk,if_true,Bool.false_eq_true,if_false,invariant,two_mul]

/-- An invariant joint observation, for instance whether two spins disagree,
has the same probability in the original ensemble and in the reference-false slice. -/
theorem relative (reverse : A→A) (twice : Function.Involutive reverse) (ref : A→Bool)
    (opposite : ∀ s, ref (reverse s)= !(ref s)) (lit : A→Bool) (mass : A→K)
    (same : ∀ s, lit (reverse s)=lit s) (fixed : ∀ s, mass (reverse s)=mass s) :
    BathCalibration.probability lit mass =
      BathCalibration.probability (fun s : Pinned ref => lit s.val) (fun s => mass s.val) := by
  unfold BathCalibration.probability
  rw [sum_pinned reverse twice ref opposite _ (fun s => by rw [same,fixed]),
    sum_pinned reverse twice ref opposite _ fixed]
  exact mul_div_mul_left _ _ (by norm_num : (2:K)≠0)

end PhysicalPnp.SpinFlip
