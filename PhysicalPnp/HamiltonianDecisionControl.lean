import PhysicalPnp.MatchingPartition
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Matrix.Notation

/-! Compare the Boolean decisions carried by the permanent and Hamiltonian-cycle
polynomials. The finite controls use public, directed, loop-free graphs. -/

open scoped BigOperators

namespace PhysicalPnp.HamiltonianDecisionControl

abbrev Graph (n : ℕ) := Matrix (Fin n) (Fin n) Bool

def usesEdges {n : ℕ} (G : Graph n) (p : Equiv.Perm (Fin n)) : Bool :=
  decide (∀ i, G i (p i) = true)

def oneOrbit {n : ℕ} (p : Equiv.Perm (Fin n)) : Bool :=
  decide (∀ i j : Fin n, ∃ t : Fin n, (⇑p)^[t.val] i = j)

theorem oneOrbit_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    oneOrbit p = true ↔ p.IsCycleOn Set.univ := by
  rw [oneOrbit, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨p.bijective.bijOn_univ, ?_⟩
    intro i _ j _
    obtain ⟨t, eq⟩ := h i j
    refine ⟨(t.val : ℤ), ?_⟩
    rw [zpow_natCast]
    change (⇑(p ^ t.val)) i = j
    rw [Equiv.Perm.coe_pow]
    exact eq
  · intro h i j
    have hf : p.IsCycleOn (↑(Finset.univ : Finset (Fin n))) := by simpa using h
    obtain ⟨k, hk, eq⟩ := hf.exists_pow_eq (Finset.mem_univ i) (Finset.mem_univ j)
    refine ⟨⟨k, by simpa using hk⟩, ?_⟩
    change (⇑p)^[k] i = j
    rw [← Equiv.Perm.coe_pow]
    exact eq

def coverCount {n : ℕ} (G : Graph n) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => usesEdges G p)).card

def tourCount {n : ℕ} (G : Graph n) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => usesEdges G p && oneOrbit p)).card

def weights (R : Type*) [Zero R] [One R] {n : ℕ} (G : Graph n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if G i j then 1 else 0

theorem cover_weight {n : ℕ} (G : Graph n) (p : Equiv.Perm (Fin n)) :
    (∏ i, weights ℕ G i (p i)) = if usesEdges G p then 1 else 0 := by
  by_cases h : ∀ i, G i (p i) = true
  · simp [weights, usesEdges, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [weights, hi])]
    simp [usesEdges, h]

theorem permanent_counts_covers {n : ℕ} (G : Graph n) :
    (weights ℕ G).permanent = coverCount G := by
  rw [← Matrix.permanent_transpose (weights ℕ G), Matrix.permanent]
  simp only [Matrix.transpose_apply, cover_weight]
  exact Finset.sum_boole _ _

open Classical in
noncomputable def hc (n : ℕ) (F : Type*) [CommSemiring F] : MvPolynomial (MatchingPartition.Entry n) F :=
  ∑ p : Equiv.Perm (Fin n) with p.IsCycleOn Set.univ, ∏ i, MvPolynomial.X (i, p i)

theorem hc_counts_tours {n : ℕ} (G : Graph n) :
    MvPolynomial.eval (fun e => weights ℕ G e.1 e.2) (hc n ℕ) = tourCount G := by
  classical
  simp only [hc, map_sum, map_prod, MvPolynomial.eval_X, cover_weight]
  rw [Finset.sum_boole, Finset.filter_filter]
  unfold tourCount
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
  rw [oneOrbit_iff, and_comm]

theorem tour_positive_iff {n : ℕ} (G : Graph n) :
    0 < tourCount G ↔ ∃ p : Equiv.Perm (Fin n), (∀ i, G i (p i) = true) ∧ p.IsCycleOn Set.univ := by
  simp [tourCount, Finset.card_pos, Finset.Nonempty, usesEdges, oneOrbit_iff]

/-- A walk of at most the given number of directed edges. -/
def reachable {n : ℕ} (G : Graph n) : ℕ → Fin n → Fin n → Bool
  | 0, i, j => decide (i = j)
  | k + 1, i, j => decide (i = j) || decide (∃ z, G i z = true ∧ reachable G k z j = true)

theorem reachable_sound {n : ℕ} (G : Graph n) (k : ℕ) (i j : Fin n) (h : reachable G k i j = true) :
    Relation.ReflTransGen (fun u v => G u v = true) i j := by
  induction k generalizing i with
  | zero =>
    have eq : i = j := by simpa [reachable] using h
    exact eq ▸ Relation.ReflTransGen.refl
  | succ k ih =>
    simp only [reachable, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨z, edge, path⟩
    · exact h ▸ Relation.ReflTransGen.refl
    · exact (ih z path).head edge

def outDegree {n : ℕ} (G : Graph n) (i : Fin n) := (Finset.univ.filter fun j => G i j).card
def inDegree {n : ℕ} (G : Graph n) (j : Fin n) := (Finset.univ.filter fun i => G i j).card

/-- The rows list the outgoing neighbors, with vertices numbered from zero. -/
def yesGraph : Graph 5 :=
  ![![false, true,  true,  true,  false],
    ![true,  false, false, true,  true ],
    ![true,  true,  false, false, false],
    ![false, true,  false, false, true ],
    ![false, false, true,  false, false]]

private def labels := Equiv.swap (2 : Fin 5) 3
def noGraph := yesGraph.submatrix labels id

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem census : (coverCount yesGraph, coverCount noGraph, tourCount yesGraph, tourCount noGraph) =
    (3, 3, 3, 0) := by decide +kernel

theorem same_degrees : ∀ i, outDegree yesGraph i = outDegree noGraph i ∧
    inDegree yesGraph i = inDegree noGraph i ∧ yesGraph i i = false ∧ noGraph i i = false := by
  decide +kernel

theorem connected : ∀ i j, reachable yesGraph 4 i j = true ∧ reachable noGraph 4 i j = true := by
  decide +kernel

theorem same_curve (R : Type*) [CommSemiring R] :
    MatchingPartition.partition (weights R yesGraph) = MatchingPartition.partition (weights R noGraph) := by
  funext q
  exact (MatchingPartition.relabel_readings (weights R yesGraph) labels q).symm

theorem curve_cannot_decide (R : Type*) [CommSemiring R] :
    ¬ ∃ read : (R → R) → Bool, ∀ G : Graph 5,
      read (MatchingPartition.partition (weights R G)) = true ↔ 0 < tourCount G := by
  rintro ⟨read, correct⟩
  have yes : tourCount yesGraph = 3 := congrArg (fun p => p.2.2.1) census
  have no : tourCount noGraph = 0 := congrArg (fun p => p.2.2.2) census
  have h := (correct yesGraph).mpr (by omega)
  rw [same_curve R] at h
  have := (correct noGraph).mp h
  omega

/-- Boolean data sees the same values after adding any such correction to a
polynomial representative. -/
theorem boolean_corrections {ι R : Type*} [Fintype ι] [CommRing R]
    (f : MvPolynomial ι R) (h : ι → MvPolynomial ι R) (bits : ι → Bool) :
    let b : ι → R := fun i => if bits i then 1 else 0
    MvPolynomial.eval b (f + ∑ i, (MvPolynomial.X i ^ 2 - MvPolynomial.X i) * h i) =
      MvPolynomial.eval b f := by
  intro b
  have vanish (i : ι) : b i ^ 2 - b i = 0 := by cases eq : bits i <;> simp [b, eq]
  simp only [map_add, map_sum, map_mul, map_sub, map_pow, MvPolynomial.eval_X, vanish, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- In the union of two covers, if alternating between them visits every index,
then retaining a valid cover forces a single choice across that orbit. -/
theorem two_cover_rigidity {n : ℕ} (p q r : Equiv.Perm (Fin n))
    (alternating : (p⁻¹ * q).IsCycleOn Set.univ)
    (allowed : ∀ i, r i = p i ∨ r i = q i) : r = p ∨ r = q := by
  classical
  by_cases some : ∃ i, r i = q i
  · right
    obtain ⟨start, first⟩ := some
    let step := p⁻¹ * q
    have closed (i : Fin n) (hi : r i = q i) : r (step i) = q (step i) := by
      rcases allowed (step i) with useP | useQ
      · have same : step i = i := r.injective (useP.trans (by simp [step, hi]))
        simpa only [same] using hi
      · exact useQ
    have iter (k : ℕ) : r ((⇑step)^[k] start) = q ((⇑step)^[k] start) := by
      induction k with
      | zero => exact first
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact closed _ ih
    have orbit := (oneOrbit_iff _).mpr alternating
    change decide (∀ i j, ∃ t : Fin n, (⇑step)^[t.val] i = j) = true at orbit
    apply Equiv.ext
    intro j
    obtain ⟨t, reach⟩ := (of_decide_eq_true orbit) start j
    simpa only [reach] using iter t.val
  · left
    exact Equiv.ext (fun i => (allowed i).resolve_right (fun hi => some ⟨i, hi⟩))

/-- Once both alternating choices have been recovered from the public graph,
a single orbit of their relative permutation reduces the decision to two tour checks. -/
theorem two_cover_decision {n : ℕ} (G : Graph n) (p q : Equiv.Perm (Fin n))
    (edges : ∀ i j, G i j = true ↔ j = p i ∨ j = q i)
    (alternating : (p⁻¹ * q).IsCycleOn Set.univ) :
    0 < tourCount G ↔ p.IsCycleOn Set.univ ∨ q.IsCycleOn Set.univ := by
  rw [tour_positive_iff]
  constructor
  · rintro ⟨r, valid, single⟩
    rcases two_cover_rigidity p q r alternating (fun i => (edges i _).mp (valid i)) with rfl | rfl
    · exact Or.inl single
    · exact Or.inr single
  · rintro (single | single)
    · exact ⟨p, fun i => (edges i _).mpr (Or.inl rfl), single⟩
    · exact ⟨q, fun i => (edges i _).mpr (Or.inr rfl), single⟩

/-- On an even circular list, allow a shift of one or two places at each
vertex. The only covers are the two uniform shifts. A repair starting at the
two-place shift must change every successor to produce a Hamiltonian tour. -/
theorem circular_covers (k : ℕ) :
    let q := finRotate (2 * k + 4)
    let p := q ^ 2
    q.IsCycleOn Set.univ ∧ ¬ p.IsCycleOn Set.univ ∧
      (∀ i, q i ≠ i ∧ p i ≠ i ∧ p i ≠ q i) ∧
      ∀ r : Equiv.Perm (Fin (2 * k + 4)), (∀ i, r i = p i ∨ r i = q i) → r = p ∨ r = q := by
  let n := 2 * k + 4
  let q := finRotate n
  have hn : 2 ≤ n := by dsimp [n]; omega
  have moves (i : Fin n) : q i ≠ i := by
    apply Equiv.Perm.mem_support.mp
    rw [show q.support = Finset.univ from support_finRotate_of_le hn]
    exact Finset.mem_univ _
  have single : q.IsCycleOn Set.univ := by
    rw [← Set.eq_univ_of_forall moves]
    exact (isCycle_finRotate_of_le hn).isCycleOn
  have full : q.IsCycleOn (↑(Finset.univ : Finset (Fin n))) := by simpa using single
  have period (i : Fin n) (m : ℕ) : (q ^ m) i = i ↔ n ∣ m := by
    simpa only [Finset.card_univ, Fintype.card_fin] using (full.pow_apply_eq (n := m) (Finset.mem_univ i))
  have split : ¬ (q ^ 2).IsCycleOn Set.univ := by
    intro h
    have h' : (q ^ 2).IsCycleOn (↑(Finset.univ : Finset (Fin n))) := by simpa using h
    let i : Fin n := ⟨0, by omega⟩
    have half : ((q ^ 2) ^ (k + 2)) i = i := by
      rw [← pow_mul, period, show 2 * (k + 2) = n by dsimp [n]; omega]
    have bad := (h'.pow_apply_eq (Finset.mem_univ i)).mp half
    simp only [Finset.card_univ, Fintype.card_fin] at bad
    have := Nat.le_of_dvd (by omega : 0 < k + 2) bad
    dsimp [n] at this
    omega
  refine ⟨single, split, ?_, ?_⟩
  · intro i
    refine ⟨moves i, fun eq => ?_, ?_⟩
    · have := Nat.le_of_dvd (by decide : 0 < 2) ((period i 2).mp eq)
      dsimp [n] at this
      omega
    · change (q ^ 2) i ≠ q i
      rw [pow_two, Equiv.Perm.mul_apply]
      exact q.injective.ne (moves i)
  · intro r allowed
    apply two_cover_rigidity _ _ r _ allowed
    have rev : (q ^ 2)⁻¹ * q = q⁻¹ := by simp [pow_two, mul_assoc]
    rw [rev]
    exact single.inv

end PhysicalPnp.HamiltonianDecisionControl
