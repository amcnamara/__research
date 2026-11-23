import PhysicalPnp.VerifierCliquePadding

/-! Conditional summation over the copied spins leaves every equilibrium
observable of the original logical verifier unchanged at all positive temperatures. -/

namespace PhysicalPnp.CliquePaddingEquilibrium

open LocalReferenceSpin (Formula)
open VerifierCliquePadding
open IsingImprovementRadius (selectorVertex)

abbrev Copies (k : ℕ) := Bool × Fin (2*k) → Bool

def restore (F : Formula d) (k : ℕ) (a : IsingGaugeGrid.State F) (u : Copies k) : Sites F k → Bool :=
  Sum.elim a fun (side,i) => a (selectorVertex F side) ^^ u (side,i)

def relativeBits (F : Formula d) (k : ℕ) : (Sites F k → Bool) ≃ (IsingGaugeGrid.State F × Copies k) where
  toFun s := (s ∘ Sum.inl,fun (side,i) => s (.inl (selectorVertex F side)) ^^ s (.inr (side,i)))
  invFun pair := restore F k pair.1 pair.2
  left_inv s := by
    funext v
    rcases v with v|⟨side,i⟩
    · rfl
    · simp [restore]
  right_inv pair := by
    rcases pair with ⟨a,u⟩
    apply Prod.ext
    · rfl
    · funext v
      rcases v with ⟨side,i⟩
      simp [restore]

def block (k : ℕ) (u : Copies k) (side : Bool) : Fin (2*k+1) → Bool :=
  Fin.cases false fun i => u (side,i)

def penalty (k : ℕ) (u : Copies k) := ∑ side : Bool, FerromagneticClique.walls (block k u side)

theorem walls_flip {I : Type*} [Fintype I] (a : I → Bool) (b : Bool) :
    FerromagneticClique.walls (fun i => b ^^ a i) = FerromagneticClique.walls a := by
  have edge (u v : Bool) : HotChain.mismatch (b ^^ u) (b ^^ v) = HotChain.mismatch u v := by
    cases b <;> cases u <;> cases v <;> rfl
  simp [FerromagneticClique.walls,edge]

theorem split (F : Formula d) (k : ℕ) (a : IsingGaugeGrid.State F) (u : Copies k) :
    logical F k (restore F k a u) = IsingGaugeDecision.energy F a + penalty k u := by
  unfold logical penalty
  apply congrArg (IsingGaugeDecision.energy F a + ·)
  apply Finset.sum_congr rfl
  intro side _
  have bits : restore F k a u ∘ group F k side = fun i => a (selectorVertex F side) ^^ block k u side i := by
    funext i
    cases i using Fin.cases
    · simp [restore,group,block]
    · rfl
  rw [bits,walls_flip]

theorem weighted_factor {R : Type*} [CommSemiring R] (F : Formula d) (k : ℕ) (z : R) (obs : IsingGaugeGrid.State F → R) :
    (∑ s : Sites F k → Bool, obs (s ∘ Sum.inl)*z^(logical F k s)) =
      (∑ a, obs a*z^(IsingGaugeDecision.energy F a)) * (∑ u : Copies k,z^penalty k u) := by
  rw [← (relativeBits F k).symm.sum_comp (fun s => obs (s ∘ Sum.inl)*z^logical F k s),Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  change obs a * z^logical F k (restore F k a u) = _
  rw [split,pow_add,mul_assoc]

theorem expectation {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (F : Formula d) (k : ℕ) (z : R) (positive : 0 < z) (obs : IsingGaugeGrid.State F → R) :
    (∑ s : Sites F k → Bool, obs (s ∘ Sum.inl)*z^logical F k s) / (∑ s : Sites F k → Bool,z^logical F k s) =
    (∑ a, obs a*z^IsingGaugeDecision.energy F a) / (∑ a,z^IsingGaugeDecision.energy F a) := by
  have partition := weighted_factor F k z (fun _ => 1)
  simp only [one_mul] at partition
  rw [weighted_factor,partition]
  have nz : (∑ u : Copies k,z^penalty k u) ≠ 0 :=
    (Finset.sum_pos (fun u _ => pow_pos positive _) Finset.univ_nonempty).ne'
  exact mul_div_mul_right _ _ nz

theorem fiber (F : Formula d) (k : ℕ) (a : IsingGaugeGrid.State F) :
    (∀ s : State F k, read F k s ∘ Sum.inl = a →
      base F k+2*IsingGaugeDecision.energy F a ≤ energy F k s) ∧
    read F k (pack F k a) ∘ Sum.inl = a ∧
    energy F k (pack F k a) = base F k+2*IsingGaugeDecision.energy F a := by
  refine ⟨?_,?_,pack_energy F k a⟩
  · intro s old
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ?_) _).trans (rounded_bound F k s)
    rw [logical,old]
    omega
  · rw [read_pack]
    rfl

end PhysicalPnp.CliquePaddingEquilibrium
