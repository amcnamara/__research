/- A pair-surjective collection hits a whole edge of forced highs.
Each profile lacking a common report needs its own paid exception. -/
namespace HallHighEdge

variable {X A B W : Type}

/-- Map arbitrary tail profiles to their three tested bits. After
renumbering, two adjacent highs have their first two bits fixed. -/
theorem hit (a b c : X → Bool) (family : X → Prop) (p q : Bool)
    (onto : ∀ i j, ∃ x, family x ∧ a x = i ∧ b x = j)
    (high : X → Prop)
    (left : ∀ x, a x = p → b x = q → c x = false → high x)
    (right : ∀ x, a x = p → b x = q → c x = true → high x) :
    ∃ x, family x ∧ high x := by
  obtain ⟨x,h,u,v⟩ := onto p q
  refine ⟨x,h,?_⟩
  cases e : c x with
  | false => exact left x u v e
  | true => exact right x u v e

/-- For each failed profile choose a paid endpoint omitting the
target. Such endpoints are distinct since they project to one profile.
The premise describes failure for a specified ordinary candidate. -/
theorem distinct (project : A → B) (allowed : A → W → Prop)
    (bad : B → Prop) (target : W)
    (missing : ∀ b, bad b → ∃ a, project a = b ∧ ¬ allowed a target) :
    ∃ f : {b // bad b} → A, (∀ x y, f x = f y → x = y) ∧
      ∀ x, ¬ allowed (f x) target := by
  let f (x : {b // bad b}) := Classical.choose (missing x.val x.property)
  have spec (x : {b // bad b}) : project (f x) = x.val ∧ ¬ allowed (f x) target :=
    Classical.choose_spec (missing x.val x.property)
  refine ⟨f, ?_, fun x => (spec x).2⟩
  intro x y h
  exact Subtype.eq ((spec x).1.symm.trans ((congrArg project h).trans (spec y).1))

#print axioms hit
#print axioms distinct
end HallHighEdge
