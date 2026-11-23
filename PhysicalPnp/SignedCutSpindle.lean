import PhysicalPnp.SignedCutMultiflow
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Two hubs joined by positive spokes to every rim vertex. Negative bonds join consecutive
rim vertices and join the two hubs. For odd rim size at least three this is the odd
spindle of [Chakrabarti, Fleischer and Weibel](https://arxiv.org/abs/1203.4041). -/
namespace PhysicalPnp.SignedCutSpindle

open SignedCutMultiflow (cross)

abbrev Vertex (n : ℕ) := Bool ⊕ Fin n
abbrev Spoke (n : ℕ) := Bool × Fin n
abbrev Demand (n : ℕ) := Option (Fin n)

def network (n : ℕ) : SignedCutMultiflow.Network (Vertex n) (Spoke n) (Demand n) where
  tail e := .inl e.1
  head e := .inr e.2
  source d := match d with | none => .inl false | some i => .inr i
  sink d := match d with | none => .inl true | some i => .inr (finRotate n i)

def capacity (x : Vertex n → Bool) :=
  ∑ e : Spoke n,cross (x ((network n).tail e)) (x ((network n).head e))

def demand (x : Vertex n → Bool) :=
  ∑ d : Demand n,cross (x ((network n).source d)) (x ((network n).sink d))

def changes (r : Fin n → Bool) := ∑ i,cross (r i) (r (finRotate n i))

theorem demand_eq (x : Vertex n → Bool) :
    demand x=cross (x (.inl false)) (x (.inl true))+changes (fun i => x (.inr i)) := by
  rw [demand,Fintype.sum_option]; rfl

theorem changes_le (r : Fin n → Bool) : changes r≤n := by
  calc _ ≤ ∑ _ : Fin n,(1:ℕ) := Finset.sum_le_sum (fun i _ => by simp [cross]; split <;> omega)
       _ = n := by simp

private def rise (a b : Bool) : ℕ := if !a && b then 1 else 0
private def bit (a : Bool) : ℕ := if a then 1 else 0

/-- A cyclic sequence has equally many rising and falling transitions. -/
theorem even_changes (r : Fin n → Bool) : Even (changes r) := by
  have add : ∀ a b,cross a b=rise a b+rise b a := by decide
  have telescope : ∀ a b,bit a+rise a b=bit b+rise b a := by decide
  have count := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n))=Finset.univ)
    (fun i _ => telescope (r i) (r (finRotate n i)))
  simp only [Finset.sum_add_distrib] at count
  rw [Equiv.sum_comp (finRotate n) (fun i => bit (r i))] at count
  refine ⟨∑ i,rise (r i) (r (finRotate n i)),?_⟩
  simp only [changes,add,Finset.sum_add_distrib]
  omega

theorem full_changes (r : Fin n → Bool) :
    changes r=n ↔ ∀ i,r i≠r (finRotate n i) := by
  let same (i : Fin n) : ℕ := if r i=r (finRotate n i) then 1 else 0
  have one (i) : cross (r i) (r (finRotate n i))+same i=1 := by
    dsimp [cross,same]; split <;> rfl
  have count : changes r + (∑ i,same i)=n := by
    unfold changes; rw [← Finset.sum_add_distrib]; simp [one]
  constructor
  · intro full i equal
    have lower := Finset.single_le_sum (f := same) (fun j _ => Nat.zero_le (same j)) (Finset.mem_univ i)
    have h : same i=1 := if_pos equal
    omega
  · intro h
    simp [changes,cross,h]

private theorem cap_eq (x : Vertex n → Bool) :
    capacity x=∑ i,(cross (x (.inl true)) (x (.inr i))+cross (x (.inl false)) (x (.inr i))) := by
  rw [capacity,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  rfl

theorem coincident_safe (x : Vertex n → Bool) (same : x (.inl false)=x (.inl true)) : demand x≤capacity x := by
  rw [demand_eq,cap_eq]
  have cycle (a b h : Bool) : cross a b≤cross h a+cross h b := by
    cases a <;> cases b <;> cases h <;> decide
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    cycle (x (.inr i)) (x (.inr (finRotate n i))) (x (.inl true))
  simp only [Finset.sum_add_distrib] at sum ⊢
  rw [Equiv.sum_comp (finRotate n) (fun i => cross (x (.inl true)) (x (.inr i)))] at sum
  simpa [same,cross,changes] using sum

theorem split_capacity (x : Vertex n → Bool) (split : x (.inl false)≠x (.inl true)) : capacity x=n := by
  have one : ∀ a b t, a≠b → cross b t+cross a t=1 := by decide
  rw [cap_eq]
  simp [one _ _ _ split]

theorem gain_bound (x : Vertex n→Bool) : demand x≤capacity x+1 := by
  by_cases same : x (.inl false)=x (.inl true)
  · exact (coincident_safe x same).trans (Nat.le_succ _)
  · rw [split_capacity x same,demand_eq]
    have h := changes_le (fun i => x (.inr i))
    simp only [cross,if_neg same]; omega

/-- A cut improves the all-equal signed state exactly when it separates both hubs and
crosses every rim edge. Its capacity shortfall is then exactly one. -/
theorem improving_iff (x : Vertex n→Bool) :
    capacity x<demand x ↔ x (.inl false)≠x (.inl true) ∧ ∀ i,x (.inr i)≠x (.inr (finRotate n i)) := by
  by_cases same : x (.inl false)=x (.inl true)
  · simp [same,not_lt_of_ge (coincident_safe x same)]
  · rw [split_capacity x same,demand_eq]
    simp only [cross,if_neg same,true_and, same, not_false_eq_true,if_false]
    rw [← full_changes,and_iff_right same]
    have h := changes_le (fun i => x (.inr i))
    omega

theorem odd_cuts {n : ℕ} (odd : Odd n) (x : Vertex n → Bool) : demand x≤capacity x := by
  by_contra! improves
  have full := (full_changes _).2 ((improving_iff x).1 improves).2
  have parity := even_changes (fun i => x (.inr i))
  rw [full] at parity
  exact (Nat.not_even_iff_odd.2 odd) parity

def alternating (n : ℕ) : Vertex n → Bool
  | .inl b => b
  | .inr i => decide (i.val%2=1)

private theorem alternating_rim {n : ℕ} (even : Even n) (i : Fin n) :
    alternating n (.inr i)≠alternating n (.inr (finRotate n i)) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have parity := Nat.even_iff.mp even
    intro eq
    have agree : (i.val%2=1) ↔ (finRotate (m+1) i).val%2=1 := decide_eq_decide.mp eq
    rw [coe_finRotate] at agree
    split at agree
    · rename_i last
      subst i
      simp only [Fin.val_last] at agree
      omega
    · omega

theorem even_gain {n : ℕ} (even : Even n) :
    capacity (alternating n)=n ∧ demand (alternating n)=n+1 := by
  refine ⟨split_capacity _ (by change false≠true; decide),?_⟩
  rw [demand_eq,(full_changes _).2 (alternating_rim even)]
  change 1+n=n+1
  omega

theorem all_cut_iff (n : ℕ) : (∀ x : Vertex n → Bool,demand x≤capacity x) ↔ Odd n := by
  refine ⟨fun h => ?_,fun odd => odd_cuts odd⟩
  by_contra notOdd
  obtain ⟨c,d⟩ := even_gain (Nat.not_odd_iff_even.mp notOdd)
  have hx := h (alternating n)
  omega

end PhysicalPnp.SignedCutSpindle
