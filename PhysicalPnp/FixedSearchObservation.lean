import PhysicalPnp.FixedSearchLightCone

/-! What part of an ordinary question can any single-head guest observe in
t ticks? An explicit guest tests the first disputed bit, including end of
input, and exactly attains the information available in the raw prefix. -/
namespace PhysicalPnp.FixedSearch

private def digit : Symbol 0 → Option Bool
  | .inl (.bit b) => some b
  | _ => none

private theorem digit_layout (x : Word) (j : ℕ) : digit (.inl (layout x [] j)) = x[j]? := by
  by_cases small : j<x.length
  · simp [layout, List.getElem?_append,small,digit,show ¬(j:ℤ)<0 by omega]
  · simp only [layout,Int.natCast_nonneg,not_false_eq_true,not_true_eq_false,if_false,
      List.map_nil,List.append_nil,Int.toNat_natCast]
    rw [List.getElem?_append_right (by simp; omega),List.getElem?_eq_none (by omega : x.length≤j)]
    cases h : j-(List.map Mark.bit x).length <;> rfl

def probe (j : ℕ) (target : Option Bool) : Machine where
  extraStates := j
  workSymbols := 0
  transition q s := if more : q.val<j then ⟨.right,.live ⟨q.val+1,by omega⟩,s⟩
    else ⟨.stay,.halt (digit s == target),s⟩

private theorem scan_probe (j : ℕ) (target : Option Bool) (x : Word) (k : ℕ) (h : k≤j) :
    (probe j target).run ((probe j target).initial x []) k =
      ⟨k,.live ⟨k,by change k < j+1; omega⟩,fun i=>.inl (layout x [] i)⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.run,ih (by omega)]
    simp [Machine.step,Machine.action,probe,show k<j by omega,Direction.offset,Function.update_eq_self]

theorem probe_halts (j : ℕ) (target : Option Bool) (x : Word) :
    ((probe j target).run ((probe j target).initial x []) (j+1)).control = .halt (x[j]? == target) := by
  rw [Machine.run,scan_probe j target x j le_rfl]
  simp [Machine.step,Machine.action,probe,digit_layout]

theorem exact_observation (x y : Word) (t : ℕ) :
    (∀ tab : Program.Table, Program.answer tab t x = Program.answer tab t y) ↔ x.take t = y.take t := by
  constructor
  · intro all
    apply List.ext_getElem?
    intro j
    by_cases small : j<t
    · rw [List.getElem?_take,List.getElem?_take,if_pos small,if_pos small]
      let M := probe j x[j]?
      have tested (w : Word) : Program.answer (Program.source M) t w = (w[j]? == x[j]?) := by
        have stop : (M.run (M.initial w []) (j+1)).control = .halt (w[j]? == x[j]?) := probe_halts j x[j]? w
        simpa only [Program.decode_spelling] using Program.simulate_halt M w (by omega : j+1≤t) stop
      have eq := (tested x).symm.trans ((all (Program.source M)).trans (tested y))
      rw [beq_self_eq_true] at eq
      exact (beq_iff_eq.mp eq.symm).symm
    · simp [List.getElem?_take,small]
  · intro same tab
    by_cases long : t≤x.length
    · have fits : t≤(x.take t).length := by simp [long]
      have agree := Program.answer_prefix tab (x.take t) (x.drop t) (y.drop t) t fits
      rwa [List.take_append_drop,same,List.take_append_drop] at agree
    · have size := congrArg List.length same
      simp only [List.length_take] at size
      have eq : x=y := by simpa [List.take_of_length_le (by omega : x.length≤t),
        List.take_of_length_le (by omega : y.length≤t)] using same
      rw [eq]

end PhysicalPnp.FixedSearch
