namespace JointDemandReply

-- The predicates are the full error images, with their coefficients quantified.
theorem noJoint {I : Type} (x : I → Nat) (range : ∀ i, x i ≤ 13)
    (ter qu : (I → Nat) → Prop)
    (block : ∀ a b, ter a → qu b → ∃ i, a i = 0 ∧ b i = 0)
    (p : ter (fun i => (x i+1)%3)) (q : qu (fun i => (x i+1)%5)) : False := by
  obtain ⟨i,h,g⟩ := block _ _ p q
  have := range i
  omega

theorem actual (s : Nat) (h : s ≤ 1) :
    13*s ≤ 13 ∧ (13*s+s+s)%3=0 ∧ (13*s+s+s)%5=0 := by omega

theorem separate : (2+1)%3=0 ∧ (4+1)%5=0 ∧ (2+1)%5≠0 ∧ (4+1)%3≠0 := by
  decide

private theorem maximum (xs : List Nat) (hp : 0 < xs.sum) :
    ∃ a ∈ xs, 0 < a ∧ xs.sum ≤ xs.length * a := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons] at hp ⊢
    by_cases h : 0 < xs.sum
    · obtain ⟨a,ha,pa,ba⟩ := ih h
      by_cases t : x ≤ a
      · refine ⟨a, List.mem_cons_of_mem _ ha, pa, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · have u := Nat.mul_le_mul_left xs.length (show a ≤ x by omega)
        refine ⟨x, by simp, by omega, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]
        omega
    · refine ⟨x, by simp, by omega, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem chooseReply (answers : List Nat) (cost K : Nat) (rate : Nat)
    (number : answers.length ≤ rate)
    (mass : K ≤ 2 * (cost * answers.sum)) (pos : 0 < K) :
    ∃ a ∈ answers, 0 < a ∧ K ≤ 2 * (cost * rate * a) := by
  have hp : 0 < answers.sum := by
    by_cases h : answers.sum = 0
    · rw [h,Nat.mul_zero] at mass
      omega
    · omega
  obtain ⟨a,ha,pa,ba⟩ := maximum answers hp
  refine ⟨a,ha,pa,?_⟩
  rw [Nat.mul_assoc cost rate a]
  exact Nat.le_trans mass (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left cost
    (Nat.le_trans ba (Nat.mul_le_mul_right a number))))

#print axioms noJoint
#print axioms actual
#print axioms separate
#print axioms chooseReply
end JointDemandReply
