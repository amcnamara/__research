import PhysicalPnp.GroundReadoutGadgets
import PhysicalPnp.GroundReadoutPairProjection

/-! A proper majority-closed Boolean relation omits a whole two-coordinate
pattern. We count that cylinder in the visible cube, independently of the
number of hidden spins or the degeneracy above a visible assignment. -/
namespace PhysicalPnp.GroundReadoutDensity

open GroundReadoutPairProjection (Closed)
open GroundReadoutMajority (Ground Probe read)
open SignedGroundMedian (energy)
open SignedCut (Network)
noncomputable section

abbrev Cube (n : ℕ) := Fin n → Bool

def rows (R : Cube n → Prop) : Finset (Cube n) := by
  classical exact Finset.univ.filter R

@[simp] theorem mem_rows (R : Cube n → Prop) (x : Cube n) : x ∈ rows R ↔ R x := by
  classical simp [rows]

theorem total (n : ℕ) : Fintype.card (Cube n) = 2^n := by simp [Cube,Fintype.card_fun]

def agrees (S : Finset (Fin n)) (y x : Cube n) := ∀ i ∈ S, x i = y i

private def freeBits (S : Finset (Fin n)) (y : Cube n) :
    ↥(rows (agrees S y)) ≃ (↥Sᶜ → Bool) where
  toFun u i := u.val i.val
  invFun q := ⟨fun i => if h : i ∈ S then y i else q ⟨i,Finset.mem_compl.mpr h⟩,
    (mem_rows ..).mpr (fun i h => by simp [h])⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ S
    · simpa only [h, dite_true] using ((mem_rows ..).mp u.property i h).symm
    · simp [h]
  right_inv q := by
    funext i
    simp [Finset.mem_compl.mp i.property]

theorem cylinder_card (S : Finset (Fin n)) (y : Cube n) :
    (rows (agrees S y)).card = 2^(n-S.card) := by
  simpa [Fintype.card_fun,Finset.card_compl] using Fintype.card_congr (freeBits S y)

/-- Every rejected row certifies a forbidden cylinder on at most two sites.
This includes empty relations and unary restrictions. -/
theorem forbidden (R : Cube n → Prop) (hclosed : Closed R) (positive : 0 < n)
    (y : Cube n) (reject : ¬R y) :
    ∃ S : Finset (Fin n), S.card ≤ 2 ∧ rows (agrees S y) ⊆ (rows R)ᶜ := by
  letI : Nonempty (Fin n) := ⟨⟨0,positive⟩⟩
  obtain ⟨i,j,no⟩ := GroundReadoutPairProjection.rejection_pair R hclosed y reject
  refine ⟨{i,j},(Finset.card_insert_le i {j}).trans (by simp),?_⟩
  intro x h
  apply Finset.mem_compl.mpr
  intro accepted
  have eq := (mem_rows ..).mp h
  rcases no x ((mem_rows ..).mp accepted) with l|r
  · exact l (eq i (by simp))
  · exact r (eq j (by simp))

theorem omitted (R : Cube n → Prop) (hclosed : Closed R) (two : 2 ≤ n)
    (proper : ∃ y, ¬ R y) : 2^(n-2) ≤ (rows R)ᶜ.card := by
  obtain ⟨y,h⟩ := proper
  obtain ⟨S,small,sub⟩ := forbidden R hclosed (by omega) y h
  calc
    2^(n-2) ≤ 2^(n-S.card) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (rows (agrees S y)).card := (cylinder_card S y).symm
    _ ≤ _ := Finset.card_le_card sub

theorem split_power (n d : ℕ) (enough : d ≤ n) : 2^n = 2^d * 2^(n-d) := by
  conv_lhs => rw [show n = d+(n-d) by omega, pow_add]

theorem gap (R : Cube n → Prop) (closed : Closed R) (two : 2 ≤ n)
    (proper : ∃ y, ¬ R y) : 4*(rows R).card ≤ 3*2^n := by
  have miss := omitted R closed two proper
  rw [Finset.card_compl,total] at miss
  have bounded := Finset.card_le_univ (rows R)
  rw [total] at bounded
  have four : 2^n = 4*2^(n-2) := split_power n 2 two
  omega

/-- Every satisfying visible word has a single simultaneous witnessing
configuration attaining the common lower bound and passing all binary tests.
Every such configuration projects to a satisfying visible word. Ports may
repeat, use arbitrary public spin frames, and leave other spins hidden. -/
def Physical (R : Cube n → Prop) : Prop :=
  ∃ (s m j : ℕ) (G : Network (Fin s) (Fin m)) (w : Fin m → ℝ) (f : Fin s → Bool → ℝ)
    (A : ℝ) (checks : Fin j → Probe (Fin s)) (port : Fin n → Fin s) (frame : Fin n → Bool),
    (∀ e, 0 ≤ w e) ∧ (∀ x, A ≤ energy G w f x) ∧ (∀ e, G.negative e = false) ∧
      ∀ u, R u ↔ ∃ x, Ground G w f A checks x ∧ read port frame x = u

theorem ternary_model (r : GroundReadoutGate.Predicate) :
    Physical (fun u => r u = true) ↔ GroundReadoutGadgets.Physical r := Iff.rfl

theorem physical_closed (R : Cube n → Prop) (physical : Physical R) : Closed R := by
  obtain ⟨_,_,_,G,w,f,A,checks,port,frame,pos,floor,attr,spec⟩ := physical
  intro a b c ha hb hc
  exact GroundReadoutMajority.projected G w f pos A floor attr checks port frame R spec ha hb hc

theorem physical_gap (R : Cube n → Prop) (physical : Physical R) (two : 2 ≤ n)
    (proper : ∃ y, ¬R y) : 4*(rows R).card ≤ 3*2^n := gap R (physical_closed R physical) two proper

end
end PhysicalPnp.GroundReadoutDensity
