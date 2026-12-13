import Std.Tactic

/-!
X consists only of positive inputs with the chosen switch disabled.
The upper punctures are at the corresponding switch-enabled inputs.
Unlike HallNineNameReports.reduction the actual lower selector need not
have any prescribed first report. Construct another selector on X.
-/
namespace HallPuncturesAfterOneDisabledSwitch

variable {X E W : Type}

def lawful (le : X → X → Prop) (ok : X → W → Prop)
    (pick : X → W) (level : X → Nat) :=
  (∀ x, ok x (pick x) ∧ 1 ≤ level x) ∧
  ∀ x y, le x y → level x ≤ level y ∧ (pick x ≠ pick y → level x < level y)

variable (le : X → X → Prop) (ok : X → W → Prop) [DecidableRel ok]
    (k : Nat) (positive : 1 ≤ k)
    (hard : ∀ p l, lawful le ok p l → ∃ x, k < l x)
    (up : ∀ x y w, le x y → ok x w → ok y w)
    (a : W) (hole : E → X)
    (cover : ∀ x, ¬ok x a → ∃ e, le x (hole e))
    (p : X → W) (l : X → Nat) (valid : lawful le ok p l)

include positive hard up cover valid

/-- On the lower slice, a legal initial word would give just one additional
run above the most expensive puncture. The puncture may depend on the slice. -/
theorem expensive : ∃ e, k ≤ l (hole e) := by
  apply Classical.byContradiction
  intro low
  have cap (x : X) (absent : ¬ok x a) : l x < k := by
    obtain ⟨e, below⟩ := cover x absent
    have t := (valid.2 x _ below).1
    have bad : ¬k ≤ l (hole e) := fun q => low ⟨e,q⟩
    omega
  let f := fun x => if ok x a then a else p x
  let cost := fun x => if ok x a then k else l x
  have allowed : lawful le ok f cost := by
    constructor
    · intro x
      by_cases hx : ok x a
      · simp [f,cost,hx,positive]
      · simpa [f,cost,hx] using valid.1 x
    · intro x y xy
      by_cases hx : ok x a
      · simp [f,cost,hx,up x y a xy hx]
      by_cases hy : ok y a
      · simp only [f,cost,if_neg hx,if_pos hy]
        exact ⟨Nat.le_of_lt (cap x hx), fun _ => cap x hx⟩
      · simpa [f,cost,hx,hy] using valid.2 _ _ xy
  obtain ⟨x, high⟩ := hard f cost allowed
  by_cases hx : ok x a
  · simp [cost,hx] at high
  · simp only [cost,if_neg hx] at high
    exact Nat.lt_asymm high (cap x hx)

/-- At a tight common cap one upper answer must survive the erasure.
Apply separately to each available switch. -/
theorem survives (before : E → W) (height : E → Nat)
    (tight : ∀ e, height e ≤ k)
    (cross : ∀ e, l (hole e) ≤ height e ∧
       (p (hole e) ≠ before e → l (hole e) < height e)) :
    ∃ e, l (hole e) = k ∧ height e = k ∧ before e = p (hole e) := by
  obtain ⟨e, h⟩ := expensive le ok k positive hard up a hole cover p l valid
  have near := tight e
  have ⟨mono, strict⟩ := cross e
  have eq : before e = p (hole e) := by
    apply Eq.symm
    exact Classical.byContradiction fun diff => Nat.not_lt_of_ge (Nat.le_trans near h) (strict diff)
  exact ⟨e, by omega, by omega, eq⟩

#print axioms expensive
#print axioms survives

end HallPuncturesAfterOneDisabledSwitch
