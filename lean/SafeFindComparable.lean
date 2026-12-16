import SafeFindSerialize

/-! Every raw string either contains a first complete record or can
be completed. The consumer need not know which case applies. -/
namespace SafeFind

def Cover (A : Type) [Wire A] (w : List Bool) :=
  (∃ a : A, ∃ z : List Bool, w=serialize a ++ z) ∨ (∃ a : A, ∃ z : List Bool, serialize a=w++z)

variable {A B : Type} [Wire A] [Wire B]

theorem list_cover (ha : ∀ w, Cover A w) (w : List Bool) : Cover (List A) w := by
  cases w with
  | nil => exact Or.inr ⟨[],[false],rfl⟩
  | cons x l =>
    cases x
    · exact Or.inl ⟨[],l,rfl⟩
    rcases ha l with ⟨a,z,rfl⟩|⟨a,z,e⟩
    · have lt : z.length < (true::(serialize a ++ z)).length := by simp; omega
      rcases list_cover ha z with ⟨as,u,rfl⟩|⟨as,u,h⟩
      · exact Or.inl ⟨a::as,u,by simp [put_cons]⟩
      · exact Or.inr ⟨a::as,u,by simp [put_cons,h]⟩
    · exact Or.inr ⟨[a],z++[false],by simp [put_cons,e,put_nil]⟩
termination_by w.length

theorem covers {X : Type} [c : Wire X] : ∀ w, Cover X w := by
  induction c with
  | num =>
    intro w
    induction w with
    | nil => exact Or.inr ⟨0,[false],rfl⟩
    | cons x w ih =>
      cases x
      · exact Or.inl ⟨0,w,rfl⟩
      rcases ih with ⟨n,z,rfl⟩|⟨n,z,h⟩
      · exact Or.inl ⟨n+1,z,by simp [put_num,digits_succ]⟩
      · exact Or.inr ⟨n+1,z,by rw [List.cons_append,←h,put_num,put_num,digits_succ]; rfl⟩
  | flag =>
    intro w
    cases w with
    | nil => exact Or.inr ⟨false,[false],rfl⟩
    | cons b w => exact Or.inl ⟨b,w,rfl⟩
  | @pack A B f g ha hb =>
    intro w
    rcases ha w with ⟨a,z,rfl⟩|⟨a,z,e⟩
    · rcases hb z with ⟨b,u,rfl⟩|⟨b,u,h⟩
      · exact Or.inl ⟨(a,b),u,by simp [put_pair]⟩
      · exact Or.inr ⟨(a,b),u,by simp [put_pair,h]⟩
    · obtain ⟨b,_⟩ : ∃ b : B, True := by
        rcases hb [] with ⟨b,_⟩|⟨b,_⟩ <;> exact ⟨b,trivial⟩
      exact Or.inr ⟨(a,b),z++serialize b,by simp [put_pair,e]⟩
  | arr _ h => exact list_cover h

#print axioms covers
end SafeFind
