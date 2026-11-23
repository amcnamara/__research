import PhysicalPnp.SignedCutSpindleFlow
import PhysicalPnp.SignedCut

/-! Physical unit bonds for the odd spindle. The all-equal assignment breaks every
demand bond and satisfies every spoke. Flipping any set changes this energy by the
number of positive spokes cut minus the number of negative demands cut. -/
namespace PhysicalPnp.SignedCutSpindle

open SignedCutMultiflow (cross Flow)

abbrev Bond (n : ℕ) := Spoke n ⊕ Demand n

def ising (n : ℕ) : SignedCut.Network (Vertex n) (Bond n) where
  left := Sum.elim (network n).tail (network n).source
  right := Sum.elim (network n).head (network n).sink
  negative := Sum.elim (fun _ => false) (fun _ => true)

def flat (n : ℕ) : Vertex n→Bool := fun _ => false

theorem flat_energy (n : ℕ) : SignedCut.energy (ising n) (flat n)=n+1 := by
  simp [SignedCut.energy,Fintype.sum_sum_type,SignedCut.cost,ising,flat,IsingSignedPatch.edgeCost,
    HotChain.mismatch,Demand]

theorem cut_weight (x : Vertex n→Bool) :
    SignedCut.weight (ising n) (flat n) x=(capacity x:ℤ)-(demand x:ℤ) := by
  have plus (a b : Bool) : (if a ^^ b then (1:ℤ) else 0)=(cross a b:ℤ) := by cases a <;> cases b <;> rfl
  have minus (a b : Bool) : (if a ^^ b then (-1:ℤ) else 0)= -(cross a b:ℤ) := by cases a <;> cases b <;> rfl
  simp only [SignedCut.weight,Fintype.sum_sum_type,SignedCut.crosses,SignedCut.polarity,SignedCut.cost,
    ising,Sum.elim_inl,Sum.elim_inr,flat,IsingSignedPatch.edgeCost,HotChain.mismatch,
    Bool.not_false,Bool.false_eq_true,Nat.one_ne_zero,if_false,if_true,decide_true,plus,minus,capacity,demand,Nat.cast_sum,
    Finset.sum_neg_distrib,sub_eq_add_neg]

theorem energy_change (x : Vertex n→Bool) :
    (SignedCut.energy (ising n) x:ℤ) = n+1+(capacity x:ℤ)-(demand x:ℤ) := by
  have eq := SignedCut.weight_eq (ising n) (flat n) x
  have flip : SignedCut.flip (flat n) x=x := by funext i; simp [flat,SignedCut.flip]
  rw [cut_weight,flat_energy,flip] at eq
  omega

theorem flat_optimal_iff (n : ℕ) :
    (∀ x : Vertex n→Bool, SignedCut.energy (ising n) (flat n)≤SignedCut.energy (ising n) x) ↔ Odd n := by
  rw [← SignedCut.optimal_iff,← all_cut_iff]
  simp [cut_weight,sub_nonneg]

theorem improving_energy (x : Vertex n→Bool) :
    SignedCut.energy (ising n) x<SignedCut.energy (ising n) (flat n) ↔
      x (.inl false)≠x (.inl true) ∧ ∀ i,x (.inr i)≠x (.inr (finRotate n i)) := by
  rw [← improving_iff,flat_energy]
  have eq := energy_change x
  omega

theorem odd_ground {n : ℕ} (odd : Odd n) :
    (∀ x,SignedCut.energy (ising n) x≥n+1) ∧ SignedCut.energy (ising n) (flat n)=n+1 := by
  refine ⟨?_,flat_energy n⟩
  intro x
  rw [← flat_energy]
  exact (flat_optimal_iff n).2 odd x

theorem even_ground {n : ℕ} (even : Even n) :
    (∀ x,SignedCut.energy (ising n) x≥n) ∧ SignedCut.energy (ising n) (alternating n)=n := by
  constructor
  · intro x; have b := gain_bound x; have eq := energy_change x; omega
  · obtain ⟨cap,dem⟩ := even_gain even
    have eq := energy_change (alternating n)
    rw [cap,dem] at eq
    omega

/-- Ground-state certification by fractional paths is sufficient and fails to be necessary
on each odd member, including when the capacity shortfall per spoke is arbitrarily small. -/
theorem odd_obstruction {n : ℕ} (hn : 3≤n) (odd : Odd n) :
    (∀ x,SignedCut.energy (ising n) (flat n)≤SignedCut.energy (ising n) x) ∧
    (∀ C : ℝ,(∃ F : Flow (network n),∀ e,F.load e≤C) ↔ 1+1/(n:ℝ)≤C) ∧
    ¬∃ F : Flow (network n),∀ e,F.load e≤1 :=
  ⟨(flat_optimal_iff n).2 odd,routable_iff (by omega),no_unit_routing (by omega)⟩

end PhysicalPnp.SignedCutSpindle
