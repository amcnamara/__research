import ActiveFusionProjection
import ActiveFusionProbability

namespace CompactFusion.Active

open scoped Classical

variable {J I H R : Type*}

/-- The same exposed meet works when the output need not vanish. It suffices
that its private negative hits miss one column of the positive row. -/
theorem exposed_miss (F : Witness (BitString J))
    (opp : ∀ i, ¬ F.accepts (fun z => z i ≠ F.x i))
    (D : DAG I (BitString J)) (g t : BitString J → Prop)
    {a b o : I} (gate : D.node o = .meet a b)
    (left : ∀ z, D.val a z ↔ (g z ∨ t z))
    (right : ∀ z, D.val b z ↔ (g z ∨ ¬ t z))
    (both : F.accepts t ∧ F.accepts (fun z => ¬ t z))
    (yes : g F.x) (miss : ¬ Projects F.neg F.x g) :
    D.val o F.x ∧ Loss D F o := by
  refine ⟨((D.andGate gate).2.2 _).mpr
    ⟨(left _).mpr (.inl yes), (right _).mpr (.inl yes)⟩, a, b, gate, ?_, ?_, ?_⟩
  · exact F.up (fun z _ hz => (left z).mpr (.inr hz)) both.1
  · exact F.up (fun z _ hz => (right z).mpr (.inr hz)) both.2
  · intro acc
    apply miss
    apply greatest F opp
    refine F.up ?_ acc
    intro z _ hz
    obtain ⟨l, r⟩ := ((D.andGate gate).2.2 z).mp hz
    rcases (left z).mp l with v|v
    · exact v
    · exact ((right z).mp r).resolve_right (fun h => h v)

variable [Fintype H] [Fintype R]

/-- For one fixed witness, pick a hash with weights w. Its positive hit has
probability p. Each joint hit with a listed negative has probability at most
p squared. At hits with no loss, at least c rows must also be hit. -/
theorem coverage_cost
    (w : H → ℝ) (nn : ∀ h, 0 ≤ w h)
    (hit loss : H → Prop) (neg : H → R → Prop)
    (c p : ℝ) (hc : 0 ≤ c) (prob : Count.mass w hit = p)
    (pairs : ∀ i, Count.mass w (fun h => hit h ∧ neg h i) ≤ p*p)
    (covers : ∀ h, hit h → ¬ loss h →
        c ≤ ∑ i, if neg h i then (1:ℝ) else 0) :
    c*p ≤ c * Count.mass w loss + (Fintype.card R : ℝ) * (p*p) := by
  have localBound (h : H) :
      c * (if hit h then w h else 0) ≤ c * (if loss h then w h else 0) +
      ∑ i, if hit h ∧ neg h i then w h else 0 := by
    by_cases yes : hit h
    · by_cases bad : loss h
      · rw [if_pos yes, if_pos bad]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
          by split <;> simp [nn h])
      · have e := mul_le_mul_of_nonneg_right (covers h yes bad) (nn h)
        rw [Finset.sum_mul] at e
        simpa only [yes, bad, true_and, if_true, if_false, ite_mul, one_mul,
          mul_zero, zero_mul, zero_add] using e
    · simp only [yes, false_and, if_false, mul_zero, Finset.sum_const_zero, add_zero]
      exact mul_nonneg hc (by split <;> simp [nn h])
  have s := Finset.sum_le_sum (s := Finset.univ) (fun h _ => localBound h)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm
    (f := fun h i => if hit h ∧ neg h i then w h else 0)] at s
  have ub := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pairs i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ub
  unfold Count.mass at prob
  rw [prob] at s
  refine s.trans (add_le_add le_rfl (le_trans ?_ ub))
  refine Finset.sum_le_sum (fun i _ => ?_)
  unfold Count.mass
  refine Finset.sum_le_sum (fun h _ => ?_)
  by_cases e : hit h ∧ neg h i
  · rw [if_pos e, if_pos e]
  · rw [if_neg e, if_neg e]

#print axioms CompactFusion.Active.exposed_miss
#print axioms CompactFusion.Active.coverage_cost

end CompactFusion.Active
